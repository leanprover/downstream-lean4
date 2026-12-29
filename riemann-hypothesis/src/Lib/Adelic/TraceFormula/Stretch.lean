module

public import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.Adelic.Adeles.StrongApproximation

/-!
# Rational points that pair short lattice vectors non-trivially

Let `y, y'` be vectors of the lattice of `V.move x` whose lengths have product at most `δ`, and let
`γ` be a rational point such that `x⁻¹ γ x` has finite part in a compact set. If `⟨y', γ y⟩` is not
`0`, then `(c δ)^f` times the product of `‖x⁻¹ γ x‖` over the `f` infinite places is at least `1`,
for a constant `c` that depends only on `V` and the compact set, because a non-zero algebraic
integer has norm at least `1`.

* `New.Space.exists_one_le_pow_mul_prod_norm`: the lower bound.

Notions from other files:
* `Space E n s`: a matrix `V.J` of a hermitian form on `E^n`, for `E` a field with a CM type
  (`CMType E`) whose embedding `Φ w` into `ℂ` gives the infinite place `w`, with an adelic basis
  `V.x` in which the form is `diag s` at infinity and `1` at the finite places; `V.move g` has the
  basis `V.x g`.
* `V.vecAtPoint y` is the adelic vector of coordinates of `y` in the basis `V.x`; `V.archCoords y`
  is its archimedean part, `V.coordsAt w y` its part at the infinite place `w`, and `V.baseLattice`
  is the lattice of the `y` for which its finite part is integral.
* `G E s` is the adelic unitary group, the product of the part at infinity and the finite part
  `Gf E n`; `V.ratEmbed γ` is the element of `G E s` given by a rational point `γ` of `U V.J`, the
  unitary group of the form `V.J` over `E`, in the basis `V.x`.
-/

@[expose] public section

open NumberField Matrix Fintype Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

section MovedPoint

variable (x : G E s) (γ : U V.J)

/-- Let `x` lie in the adelic unitary group `G E s` (first factor: the part at infinity) and let
`γ` be a rational point of `U V.J`, embedded by `ratEmbed`. At an infinite place `w` the length of
`γ b` in the coordinates `coordsAt w` of `V.move x` (the space `V` with its basis moved by `x`) is
at most the length of `b` times the operator norm of the component at `w` of `x⁻¹ γ x`. -/
lemma norm_coordsAt_mulVec_le (w : InfinitePlace E) (b : n → E) :
    ‖(V.move x).coordsAt w ((γ : Matrix n n E) *ᵥ b)‖ ≤
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ * ‖(V.move x).coordsAt w b‖ := by
  set t : G E s := x⁻¹ * V.ratEmbed γ * x
  have h_mulVec : (V.move x).coordsAt w ((γ : Matrix n n E) *ᵥ b) =
      WithLp.toLp 2 ((t.1 w : Matrix n n ℂ) *ᵥ WithLp.ofLp ((V.move x).coordsAt w b)) := by
    rw [coordsAt, V.vecAtPoint_move_mulVec x]
    ext i
    exact (evalInf w).map_mulVec t.adeleMatrix ((V.move x).vecAtPoint b) i
  rw [h_mulVec]
  exact l2_opNorm_mulVec _ _

/-- For a hermitian space `V : Space E n s` over a CM field `E` with form `V.J`, an adelic point
`x : G E s`, a rational point `γ : U V.J`, vectors `y`, `y'` in `n → E` whose archimedean lengths
`‖archCoords‖` in `V.move x` have product at most `δ`, and an infinite place `w` of `E` with
embedding `Φ w`, the modulus `‖Φ w ⟨y', γ y⟩‖` of the pairing for `V.J` is at most `δ` times the
operator norm at `w` of `x⁻¹ γ x`. -/
private lemma norm_Φ_dotProduct_le (y y' : n → E) {δ : ℝ}
    (hδ : ‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖ ≤ δ) (w : InfinitePlace E) :
    ‖Φ w (star y' ⬝ᵥ V.J *ᵥ ((γ : Matrix n n E) *ᵥ y))‖ ≤
      δ * ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ := by
  calc ‖Φ w (star y' ⬝ᵥ V.J *ᵥ ((γ : Matrix n n E) *ᵥ y))‖
      ≤ ‖(V.move x).coordsAt w y'‖ * ‖(V.move x).coordsAt w ((γ : Matrix n n E) *ᵥ y)‖ :=
        (V.move x).norm_form_le w y' ((γ : Matrix n n E) *ᵥ y)
    _ ≤ ‖(V.move x).archCoords y'‖ *
          (‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ * ‖(V.move x).archCoords y‖) := by
        grw [V.norm_coordsAt_mulVec_le x γ w y, (V.move x).norm_coordsAt_le w y',
          (V.move x).norm_coordsAt_le w y]
    _ = ‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖ *
          ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ := by ring
    _ ≤ δ * ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ := by gcongr

/-- If `c ≠ 0` clears the denominator of `γ y` in `(V.move x).baseLattice`, `y'` lies in
`(V.move x).baseLattice`, the lengths of `y` and `y'` in `V.move x` have product at most `δ`, and
`⟨y', γ y⟩ ≠ 0`, then `(c * δ) ^ f` times the product of the operator norms of `x⁻¹ γ x` at the
infinite places is at least `1`. -/
private lemma one_le_pow_mul_prod_norm_of_smul_mem {c : ℕ} (hc : c ≠ 0) {y y' : n → E} {δ : ℝ}
    (h_mem : (c : E) • ((γ : Matrix n n E) *ᵥ y) ∈ (V.move x).baseLattice)
    (hy' : y' ∈ (V.move x).baseLattice)
    (hδ : ‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖ ≤ δ)
    (h_ne : star y' ⬝ᵥ V.J *ᵥ ((γ : Matrix n n E) *ᵥ y) ≠ 0) :
    1 ≤ (c * δ) ^ Core.numInfPlaces E *
      ∏ w : InfinitePlace E, ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ := by
  set t : G E s := x⁻¹ * V.ratEmbed γ * x
  set z : E := star y' ⬝ᵥ V.J *ᵥ ((γ : Matrix n n E) *ᵥ y) with hz
  have h_int : IsIntegral ℤ ((c : E) * z) := by
    simpa only [hz, move_J, mulVec_smul, dotProduct_smul, smul_eq_mul] using
      (V.move x).isIntegral_form hy' h_mem
  have h_place (w : InfinitePlace E) :
      ‖Φ w (c * z)‖ ≤ c * δ * ‖(t.1 w : Matrix n n ℂ)‖ := by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_assoc]
    gcongr
    exact V.norm_Φ_dotProduct_le x γ y y' hδ w
  calc 1 ≤ ∏ w : InfinitePlace E, ‖Φ w (c * z)‖ :=
        one_le_prod_norm_Φ h_int (mul_ne_zero (Nat.cast_ne_zero.2 hc) h_ne)
    _ ≤ ∏ w : InfinitePlace E, c * δ * ‖(t.1 w : Matrix n n ℂ)‖ :=
        Finset.prod_le_prod₀ (fun w _ ↦ norm_nonneg _) fun w _ ↦ h_place w
    _ = (c * δ) ^ Core.numInfPlaces E * ∏ w : InfinitePlace E, ‖(t.1 w : Matrix n n ℂ)‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end MovedPoint

/-- If `⟨y', γ y⟩ ≠ 0` for short lattice vectors `y` and `y'`, then `x⁻¹ γ x` is large at infinity.
Here `x` lies in the adelic unitary group `G E s`, whose two factors are the part at infinity and
the finite part, and `γ` is a rational point of `U V.J`, embedded in `G E s` by `ratEmbed`. For a
compact set `Ω` of finite parts there is `c ≥ 0` with the following property. Let `y` and `y'` lie
in the lattice of `V.move x` (the form of `V` with the basis moved by `x`), let their lengths
`‖archCoords‖` there have product at most `δ`, let the finite part of `x⁻¹ γ x` lie in `Ω`, and
let `⟨y', γ y⟩ ≠ 0`. Then `(c δ)^f` times the product of the operator norms of `x⁻¹ γ x` at the
infinite places is at least `1`, where `f` is the number of these places. -/
theorem exists_one_le_pow_mul_prod_norm {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≥ (0 : ℝ), ∀ (x : G E s) (γ : U V.J) (y y' : n → E) (δ : ℝ),
      y ∈ (V.move x).baseLattice → y' ∈ (V.move x).baseLattice →
      ‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖ ≤ δ →
      (x⁻¹ * V.ratEmbed γ * x).2 ∈ Ω → star y' ⬝ᵥ V.J *ᵥ ((γ : Matrix n n E) *ᵥ y) ≠ 0 →
      1 ≤ (c * δ) ^ Core.numInfPlaces E *
        ∏ w : InfinitePlace E, ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ := by
  -- The integer `c` clears denominators, so `c ⟨y', γ y⟩` is a non-zero algebraic integer, of norm
  -- at least `1`. Cauchy–Schwarz bounds it at each infinite place.
  obtain ⟨c, hc, h_denom⟩ := V.exists_smul_mulVec_mem_latticeBall hΩ
  refine ⟨c, c.cast_nonneg, fun x γ y y' δ hy hy' hδ hγ h_ne ↦ ?_⟩
  -- `h_denom` needs one bound on the operator norms at all infinite places; take their supremum.
  have h_norm_le (w : InfinitePlace E) :
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ ≤
        ‖fun v : InfinitePlace E ↦ ((x⁻¹ * V.ratEmbed γ * x).1 v : Matrix n n ℂ)‖ :=
    norm_le_pi_norm (fun v : InfinitePlace E ↦ ((x⁻¹ * V.ratEmbed γ * x).1 v : Matrix n n ℂ)) w
  exact V.one_le_pow_mul_prod_norm_of_smul_mem x γ hc (h_denom hγ h_norm_le y hy).1 hy' hδ h_ne

end New.Space
