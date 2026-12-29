module

import TauCeti.Algebra.Ring.GeomSum
public import New.Congruences.Selmer.OneSystem
public import Lib.ClassField.GaloisCohomology.TameSelmerCocycles

/-!
# The failure to be tied

At a prime of norm `≡ 1` modulo `ℓ ^ N`, a Frobenius element `φ` and an inertial element `γ` commute
up to wild inertia and `ℓ ^ N`-th powers of inertia. If these act trivially and a cocycle `z`
vanishes on them, then `z(γ φ) = z(φ γ)`, which is the relation `(φ - 1) z(γ) = (γ - 1) z(φ)`.

Let `𝔮₀` be the first auxiliary prime and `s_𝔮` the slopes at the others. At a point of the line
`X_{𝔮₀} = Y`, `X_𝔮 = s_𝔮 Y` the relation puts `tie_w(z) = z(γ_w) - s_𝔮 z(φ_w)`, for `w = 𝔮, 𝔮̄`, in
the kernel of `φ_w - 1` for the twisted action. At `Y = 0` it does the same for `z(γ_w)`,
`w = 𝔮₀, 𝔮̄₀`. The valuation of a determinant bounds the length of the kernel.

* `New.Selmer.sub_one_smul_eq_of_tame`: the relation.
* `New.Selmer.selmerOnLine`: the Selmer module of the twist at a point of the line.
* `New.Selmer.IsTiedPrimes.relLength_tied_le`: the failure to be tied at the primes other than the
  first is at most `v(P¹(y))`, where `P¹ = New.Selmer.tiePolynomial`.
* `New.Selmer.IsTiedPrimes.relLength_tieRelations_le_sum_addVal_det`: the cost of dropping the ties
  at the first prime and its conjugate, at the point `0`.

Letters: `J` is the set of all auxiliary primes, `P₀ ∈ J` is the first prime `𝔮₀`, and `d` attaches
to `v ∈ J` the elements `φ_v = (d v).1.frob` and `γ_v = (d v).1.tameGenerator`, the homomorphism
`λ_v = (d v).1.character` to `ℤ / ℓ ^ N` and, for each index `i : ι`, the slope `(d v).2 i`.
Coefficients are taken modulo `ℓ ^ M`.

Notions from other files:
* `New.Selmer.IsTiedPrimes`: an auxiliary set `J` of primes with places, Frobenius elements `φ`,
  tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, and a first prime `P₀ ∈ J`.
* `New.Selmer.tieRelations`: the ties `z(γ) = s z(φ)` at the primes of a set and at their
  conjugates.
* `New.Selmer.universalChar`: the polynomial `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)`;
  `New.Selmer.selmerAtPoint` is the Selmer module `Sel(x)` of the twist by `ψ_x`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open Finset

open scoped Polynomial

variable {ℓ : ℕ}

section Affine

open Matrix.Module

variable {E O n B : Type} [Field E] [EmbeddedNumberField E] [CommRing O] [Fintype n] [DecidableEq n]
  [AddCommGroup B] [Module O B] {ρ : Gal(Ω/E) →* Matrix n n O} {c : Gal(Ω/E) → n → B}
  (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)

/-- If `g` acts through `ρ` by the scalar `α`, then the affine action `u ↦ c(g) + g u` of the
cocycle `c` has `k`-th iterate `u ↦ α ^ k u + ∑ i < k, α ^ i c(g)` at `g`. At `u = 0` this says
`c(g ^ k) = ∑ i < k, α ^ i c(g)`. -/
lemma affineAction_pow_apply {g : Gal(Ω/E)} {α : O} (hg : ρ g = α • 1) (k : ℕ) (u : n → B) :
    (affineAction hc g ^ k) u = α ^ k • u + (∑ i ∈ range k, α ^ i) • c g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, affineAction_apply, hg, smul_assoc, one_smul,
      geom_sum_succ]
    module

/-- If `g` acts through `ρ` by the scalar `α` and `∑ i < k, α ^ i = 0`, then the affine action
`u ↦ c(g) + g u` of the cocycle `c` at `g` has `k`-th power `1`: the element `g ^ k` acts trivially
and `c` vanishes at it. -/
lemma affineAction_pow_eq_one {g : Gal(Ω/E)} {α : O} (hg : ρ g = α • 1) {k : ℕ}
    (hα : ∑ i ∈ range k, α ^ i = 0) :
    affineAction hc g ^ k = 1 := by
  exact Equiv.ext fun u ↦ by
    simp [affineAction_pow_apply hc hg, hα, TauCeti.pow_eq_one_of_geom_sum_eq_zero hα]

/-- Let `c` be a locally constant cocycle and let `ρ` be trivial on inertia at `A` near `1`.
Suppose each inertial `g` acts by the affine map `u ↦ c g + ρ g • u` (`affineAction`) of exponent
dividing `q`, with `q` prime to `A`. A Frobenius of norm `k` or its inverse commutes with the
affine map of an inertial `γ` at `A` exactly when `k` is one modulo the order of that map. -/
lemma commute_affineAction_iff {A : ClosurePlace} {v : FinPlace E} (hA : IsPlaceOver A v)
    (hc_lc : IsLocallyConstant c)
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → ρ g = 1) {q k : ℕ}
    (hq : A.valuation (q : ℕ) = 1)
    (h_pow : ∀ g ∈ inertiaGroup Gal(Ω/E) A, affineAction hc g ^ q = 1) {φ γ : Gal(Ω/E)}
    (hφ : IsFrob A k φ ∨ IsFrob A k φ⁻¹) (hγ : γ ∈ inertiaGroup Gal(Ω/E) A) :
    Commute (affineAction hc φ) (affineAction hc γ) ↔
      k ≡ 1 [MOD orderOf (affineAction hc γ)] := by
  have h_near := affineAction_eq_one_near hc (hc_lc.eventually_eq 1) h_open
  let f := affineAction hc
  have at_frob {σ : Gal(Ω/E)} (hf : IsFrob A k σ) :
      Commute (f σ) (f γ) ↔ k ≡ 1 [MOD orderOf (f γ)] := by
    have conjugate := (hA.tame_inertia f h_near hq h_pow ⟨γ, hγ⟩).right k σ hf
    change f (σ * γ * σ⁻¹) = (f γ) ^ k at conjugate
    rw [map_mul, map_mul, map_inv] at conjugate
    rw [← pow_eq_pow_iff_modEq, pow_one, ← conjugate, mul_inv_eq_iff_eq_mul]
    -- `Commute` unfolds to equality of the two affine products.
    rfl
  rcases hφ with hf | hf
  · exact at_frob hf
  · simpa only [map_inv, Commute.inv_left_iff] using at_frob hf

/-- If the affine maps `u ↦ c(g) + g u` of the cocycle `c` at `g = φ` and `g = γ` commute, then
`c(γ φ) = c(φ γ)`, which is `(φ - 1) c(γ) = (γ - 1) c(φ)` by the cocycle rule. -/
lemma sub_one_smul_eq_of_commute {φ γ : Gal(Ω/E)}
    (h_comm : Commute (affineAction hc φ) (affineAction hc γ)) :
    (ρ φ - 1) • c γ = (ρ γ - 1) • c φ := by
  have h_swap : c φ + ρ φ • c γ = c γ + ρ γ • c φ := by
    simpa [affineAction_apply] using DFunLike.congr_fun h_comm.eq 0
  rw [sub_smul, sub_smul, one_smul, one_smul]
  linear_combination (norm := abel) h_swap

/-- Suppose the affine action of inertia at `A` is killed by `q` prime to `A`. For inertial `γ`
and a Frobenius `φ` or its inverse, the cocycle satisfies `(φ - 1) c(γ) = (γ - 1) c(φ)`
whenever the norm is one modulo the order of the affine map of `γ`. -/
lemma sub_one_smul_eq_of_tame {A : ClosurePlace} {v : FinPlace E} (hA : IsPlaceOver A v)
    (hc_lc : IsLocallyConstant c)
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → ρ g = 1) {q k : ℕ}
    (hq : A.valuation (q : ℕ) = 1)
    (h_pow : ∀ g ∈ inertiaGroup Gal(Ω/E) A, affineAction hc g ^ q = 1) {φ γ : Gal(Ω/E)}
    (hk : k ≡ 1 [MOD orderOf (affineAction hc γ)]) (hφ : IsFrob A k φ ∨ IsFrob A k φ⁻¹)
    (hγ : γ ∈ inertiaGroup Gal(Ω/E) A) : (ρ φ - 1) • c γ = (ρ γ - 1) • c φ :=
  sub_one_smul_eq_of_commute hc ((commute_affineAction_iff hc hA hc_lc h_open hq h_pow hφ hγ).2 hk)

end Affine

section Line

open Matrix.Module Module IsDiscreteValuationRing Polynomial

variable {E ι O n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [Fintype n] [DecidableEq n]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {S₀ J : Finset (FinPlace E)} {M N : ℕ}
  {P₀ : FinPlace E} {ρ : Gal(Ω/E) →* Matrix n n O}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in
/-- The direction of the line `X_{P₀} = Y`, `X_v = s_v Y` in the space with coordinates `X_v`,
`v ∈ J`: the entry at the prime `P₀` is `1`, and the entry at `v ≠ P₀` is the slope
`s_v = (d v).2 i` that `d` attaches to `v` and the index `i`. -/
def lineDirection {q : ℕ} (P₀ : FinPlace E) (J : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (v : J) : O :=
  if ↑v = P₀ then 1 else (d v).2 i

/-- The Selmer module at the point `Y = y` of the line with index `i`. The point `x` has coordinates
`x_{P₀} = y` and `x_v = e(s_v) y` for `v ≠ P₀` in `J`, where `s_v = (d v).2 i` (`lineDirection`).
The module is `Sel(x)` (`selmerAtPoint`) for the characters that `d` attaches to the primes of `J`:
the locally constant cocycles in `(O' / ℓ ^ M) ^ n` for the twist of `ρ` at `x` that are unramified
outside `S` and obey the linear relations `L`. -/
def selmerOnLine (ℓ M : ℕ) {q : ℕ} (ρ : Gal(Ω/E) →* Matrix n n O) (P₀ : FinPlace E)
    (J : Finset (FinPlace E)) (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι)
    {O' : Type} [CommRing O'] (e : O →+* O') (y : O') (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) : Submodule O' (Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')) :=
  selmerAtPoint ℓ M (fun v : J ↦ (d v).1.character) ρ S L e fun v : J ↦
    e (lineDirection P₀ J d i v) * y

/-- The polynomial `det ((1 + Y) A - 1)`. -/
def shiftedDet (A : Matrix n n O) : O[X] := ((1 + X : O[X]) • A.map C - 1).det

/-- Evaluating `shiftedDet A` at `y`, with coefficients mapped by `e`, gives
`det ((1 + y) e(A) - 1)`. -/
lemma eval₂_shiftedDet {O' : Type} [CommRing O'] (e : O →+* O') (y : O') (A : Matrix n n O) :
    (shiftedDet A).eval₂ e y = ((1 + y) • A.map e - 1).det := by
  rw [shiftedDet, ← coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite (eval₂ e y)]

/-- Extracts the coefficient `A.det` of degree `card n` of `shiftedDet A`, used in
`gaussVal_tiePolynomial_le` (`New/Congruences/Selmer/Line.lean`). -/
lemma coeff_shiftedDet_card (A : Matrix n n O) :
    (shiftedDet A).coeff (Fintype.card n) = A.det := by
  have h_split : (1 + X : O[X]) • A.map C - 1 = (X : O[X]) • A.map C + (A - 1).map C := by
    rw [add_smul, one_smul, Matrix.map_sub _ (map_sub C), Matrix.map_one _ C_0 C_1]
    abel
  rw [shiftedDet, h_split, coeff_det_X_add_C_card]

/-- The polynomial `P¹(Y) = ∏_w det ((1 + Y) ρ(φ_w) - 1)`, over the primes `w` of `I` and their
conjugates; here `φ_w` is the Frobenius element of the data `d` at `v ∈ I` for `w = v`, and its
conjugate inverse for the conjugate prime. -/
def tiePolynomial {q : ℕ} (ρ : Gal(Ω/E) →* Matrix n n O) (I : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) : O[X] :=
  ∏ p : I × Bool, shiftedDet (ρ (idOrConjInv p.2 (d p.1).1.frob))

omit [NumberField.IsCMField E] in
/-- For a family `h` of characters to `ℤ / q`, the twist of `ρ` by the function
`ψ_x(g) = ∏ (1 + x_j) ^ (h_j g)` is trivial at `x = 0`. So the Selmer module at the point `0`, with
the places `S` of allowed ramification and the relations `L`, is the Selmer module of `ρ` with
values in `(O / ℓ ^ M) ^ n`. -/
lemma selmerAtPoint_zero {σ : Type} [Fintype σ] {q : ℕ}
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    selmerAtPoint ℓ M h ρ S L (RingHom.id O) (fun _ : σ ↦ 0) =
      selmerModule ρ S L (QuotSpan (ℓ ^ M : O)) := by
  have h_twist : pointTwist h (fun _ ↦ 0) (.id O) ρ = ρ := funext fun g ↦ by
    simp [pointTwist, universalChar]
  rw [selmerAtPoint, h_twist, show mapRel (.id O) '' L = L by simp [mapRel.eq_def]]

/-- For the line with index `i` (the points `x_{P₀} = Y` and `x_v = s_v Y` for `v ≠ P₀`, with
`s_v = (d v).2 i`), the point at `Y = 0` is `0`. So the Selmer module `selmerOnLine` at
`Y = 0` is the Selmer module of `ρ` with values in `(O / ℓ ^ M) ^ n`. -/
lemma selmerOnLine_zero {q : ℕ} (P₀ : FinPlace E) (J : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) : selmerOnLine ℓ M ρ P₀ J d i (RingHom.id O) 0 S L =
      selmerModule ρ S L (QuotSpan (ℓ ^ M : O)) := by
  simp only [selmerOnLine, mul_zero, selmerAtPoint_zero]

omit [NumberField.IsCMField E] in
/-- If `ρ(g)` and `ρ(g')` agree modulo `ℓ ^ M`, then their images under `e : O →+* O'` act in the
same way on `(O' / ℓ ^ M) ^ n`. -/
lemma map_smul_eq_of_reduceModPow_eq {g g' : Gal(Ω/E)}
    (h_eq : reduceModPow ℓ M ρ g = reduceModPow ℓ M ρ g') {O' : Type} [CommRing O'] (e : O →+* O')
    (u : n → QuotSpan (ℓ ^ M : O')) : (ρ g).map e • u = (ρ g').map e • u := by
  let red : QuotSpan (ℓ ^ M : O) →+* QuotSpan (ℓ ^ M : O') := Ideal.quotientMap _ e (by simp)
  have h_red (g : Gal(Ω/E)) :
      ((ρ g).map e).map (Ideal.Quotient.mk _) = (reduceModPow ℓ M ρ g).map red := by
    ext i j
    simp [reduceModPow, red]
  rw [← map_mk_smul, ← map_mk_smul ((ρ g').map e), h_red, h_red, h_eq]

/-- If `y` divides all coordinates of the point `x`, then it divides `ψ_x(g) - 1`, where `ψ_x(g)` is
the value at `x` of the polynomial `universalChar h g = ∏ (1 + X_j) ^ (h_j g)`. -/
lemma dvd_eval_universalChar_sub_one {G σ O' : Type} [Monoid G] [Fintype σ] [CommRing O'] {q : ℕ}
    (h : σ → G →* Multiplicative (ZMod q)) {y : O'} {x : σ → O'} (hx_dvd : ∀ j : σ, y ∣ x j)
    (g : G) : y ∣ MvPolynomial.eval x (universalChar h g) - 1 := by
  rw [← Ideal.Quotient.eq_zero_iff_dvd]
  simp [eval_universalChar, (Ideal.Quotient.eq_zero_iff_dvd y _).2 (hx_dvd _)]

omit [NumberField.IsCMField E] in
/-- Let `h` be a finite family of characters `h_j` to `ℤ / q`, let `e : O →+* O'` be a change of
coefficients, and let `ψ_x(g) = ∏ (1 + x_j) ^ (h_j g)` be the value of `universalChar h g` at a
point `x` with coordinates in `O'`. If the `1 + x_j` are `q`-th roots of unity modulo `ℓ ^ M`, then
the twisted matrices `pointTwist h x e ρ g = ψ_x(g) e(ρ(g))` act on `(O' / ℓ ^ M) ^ n` through a
representation `R` over `O' / ℓ ^ M`, and `R(g)` is the scalar `ψ_x(g)` wherever `ρ(g) ≡ 1` modulo
`ℓ ^ M`. -/
lemma exists_monoidHom_smul_eq_pointTwist_smul {σ O' : Type} [Fintype σ] [CommRing O'] {q : ℕ}
    [NeZero q] (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (e : O →+* O') {x : σ → O'}
    (hx_pow : ∀ j : σ, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ q = 1) :
    ∃ R : Gal(Ω/E) →* Matrix n n (QuotSpan (ℓ ^ M : O')),
      (∀ (g : Gal(Ω/E)) (u : n → QuotSpan (ℓ ^ M : O')), R g • u = pointTwist h x e ρ g • u) ∧
      ∀ g : Gal(Ω/E), reduceModPow ℓ M ρ g = 1 →
        R g = algebraMap O' (QuotSpan (ℓ ^ M : O')) (MvPolynomial.eval x (universalChar h g)) •
          1 := by
  -- Modulo `ℓ ^ M`, `ψ_x` is a character `χ`; take `R = χ • ρ`.
  let B : Type := QuotSpan (ℓ ^ M : O')
  let χ : Gal(Ω/E) →* B := pointChar h (fun j ↦ algebraMap O' B (1 + x j)) hx_pow
  have hχ (g : Gal(Ω/E)) : χ g = algebraMap O' B (MvPolynomial.eval x (universalChar h g)) := by
    simp [χ, eval_universalChar]
  let red : QuotSpan (ℓ ^ M : O) →+* B := Ideal.quotientMap _ e (by simp)
  let R : Gal(Ω/E) →* Matrix n n B := twistRep red χ (reduceModPow ℓ M ρ)
  have hR (g : Gal(Ω/E)) : R g = χ g • (reduceModPow ℓ M ρ g).map red := rfl
  refine ⟨R, fun g u ↦ ?_, fun g hg ↦ by simp [hR, hχ, hg, B]⟩
  rw [← map_mk_smul]
  congr 1
  ext j k
  simp [hR, hχ, pointTwist, reduceModPow, red, B]

/-- Let `v ∤ ℓ` be a prime of the CM field `E` of norm `≡ 1` modulo `ℓ ^ N`, and let `a` consist of
a place over `v`, a Frobenius element `φ`, the tame generator `γ` and a character
(`IsAuxPrimeDataAt`). Let `S` contain `v` and its complex conjugate `star v`, let `ρ` be trivial
on inertia above `S` near `1`, and let the affine action of every element
of inertia above `S` be killed by `ℓ ^ N`. Then every locally constant cocycle `c` has
`(φ_b - 1) c(γ_b) = (γ_b - 1) c(φ_b)`. Here `g_b = idOrConjInv b g` is `g` for `b = true` and
`(τ g τ)⁻¹` for `b = false`, where `τ = cmConj` is the chosen complex conjugation of `Ω`. -/
lemma sub_one_smul_eq_of_isAuxPrimeDataAt {B : Type} [AddCommGroup B] [Module O B]
    {c : Gal(Ω/E) → n → B} (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (hc_lc : IsLocallyConstant c) {S : Set (FinPlace E)}
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaAbove S → ρ g = 1)
    (h_pow : ∀ g ∈ inertiaAbove S, affineAction hc g ^ (ℓ ^ N) = 1)
    {v : FinPlace E} {a : AuxPrimeData E (ℓ ^ N)}
    (ha : IsAuxPrimeDataAt (placesDividing E ℓ) v a) (hv : v ∈ S) (hv_star : star v ∈ S)
    (b : Bool) :
    (ρ (idOrConjInv b a.frob) - 1) • c (idOrConjInv b a.tameGenerator) =
      (ρ (idOrConjInv b a.tameGenerator) - 1) • c (idOrConjInv b a.frob) := by
  have h_tame {w : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hw : w ∈ S)
      (hℓ : w ∉ placesDividing E ℓ) {φ γ : Gal(Ω/E)} (hφ : IsFrob A v.q φ ∨ IsFrob A v.q φ⁻¹)
      (hγ : γ ∈ inertiaGroup Gal(Ω/E) A) : (ρ φ - 1) • c γ = (ρ γ - 1) • c φ :=
    sub_one_smul_eq_of_tame hc hA hc_lc (h_open.mono fun g hg hgA ↦ hg ⟨w, hw, A, hA, hgA⟩)
      (q := ℓ ^ N) (by simp [hA.valuation_natCast_eq_one_iff.2 hℓ])
      (fun g hgA ↦ h_pow g ⟨w, hw, A, hA, hgA⟩)
      (ha.norm_modEq.of_dvd (orderOf_dvd_of_pow_eq_one (h_pow γ ⟨w, hw, A, hA, hγ⟩))) hφ hγ
  cases b
  · -- At the conjugate prime, `φ_w` is the inverse of a Frobenius element.
    exact h_tame ha.isPlaceOver.conjPlace_star hv_star (by simpa using ha.notMem)
      (.inr (by simpa [idOrConjInv] using ha.isFrob.conjPlace_conjGal))
      (inv_mem (conjGal_mem_inertiaGroup_iff.2 ha.tame_gen.left))
  · exact h_tame ha.isPlaceOver hv ha.notMem (.inl ha.isFrob) ha.tame_gen.left

/-- Let `J` be a finite set of primes of the CM field `E` that lie, with their conjugates, outside
`S₀`, and let `d` attach to each `u ∈ J` a Frobenius element `φ_u`, a tame generator `γ_u` of
inertia and a character `λ_u` to `ℤ / ℓ ^ N`. This is the part of `hp` (`IsTiedPrimes`) that is
used; its conditions on the first prime `P₀`, the set `W`, the properties `V` and the slopes play no
role. Let `ρ` modulo `ℓ ^ M` (`reduceModPow`) be trivial on inertia outside `S₀`. Let `e : O →+* O'`
be a ring map, let `x` be a point over `O'` with coordinates divisible by `y`, and let
`∑ j < ℓ ^ N, α ^ j` vanish modulo `ℓ ^ M` whenever `α ≡ 1` modulo `y`. Let `g` act through the
twist `pointTwist`, the matrix `ψ_x(g) e(ρ(g))` with `ψ_x(g) = ∏_{u ∈ J} (1 + x_u) ^ (λ_u g)`, and
let `z` be a locally constant cocycle in `(O' / ℓ ^ M) ^ n` for this twist, unramified outside `S`
and obeying the linear relations `L` (`selmerAtPoint`). Then `(φ_w - 1) z(γ_w) = (γ_w - 1) z(φ_w)`
for `w` a prime `v` of `J` (`b = true`) or its conjugate (`b = false`), where `φ_w`, `γ_w` are
`φ_v`, `γ_v` or their conjugate inverses (`idOrConjInv`). -/
lemma IsTiedPrimes.frob_sub_one_smul_eq [ThePrime ℓ] (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (h_unr : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1) {O' : Type} [CommRing O']
    (e : O →+* O') {y : O'}
    (h_geom_sum : ∀ α : O', y ∣ α - 1 → (ℓ ^ M : O') ∣ ∑ j ∈ range (ℓ ^ N), α ^ j)
    {x : J → O'} (hx_dvd : ∀ w : J, y ∣ x w)
    {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {z : Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')}
    (hz : z ∈ selmerAtPoint ℓ M (fun v : J ↦ (d v).1.character) ρ S L e x) (v : J) (b : Bool) :
    (pointTwist (fun u : J ↦ (d u).1.character) x e ρ (idOrConjInv b (d v).1.frob) - 1) •
        z (idOrConjInv b (d v).1.tameGenerator) =
      (pointTwist (fun u : J ↦ (d u).1.character) x e ρ (idOrConjInv b (d v).1.tameGenerator) - 1) •
        z (idOrConjInv b (d v).1.frob) := by
  -- Modulo `ℓ ^ M` the twist is a representation `R`. Inertia off `S₀` acts by scalars `≡ 1`
  -- modulo `y`, and trivially near the identity.
  let B : Type := QuotSpan (ℓ ^ M : O')
  let lam (w : J) : Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N)) := (d w).1.character
  have h_sum {α : O'} (hα : y ∣ α - 1) : ∑ j ∈ range (ℓ ^ N), algebraMap O' B α ^ j = 0 := by
    simpa [B] using (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (h_geom_sum α hα)
  have hx_pow (w : J) : algebraMap O' B (1 + x w) ^ ℓ ^ N = 1 :=
    TauCeti.pow_eq_one_of_geom_sum_eq_zero (h_sum (by simp [hx_dvd]))
  obtain ⟨R, hR_smul, hR_scalar⟩ : ∃ R : Gal(Ω/E) →* Matrix n n B,
      (∀ (g : Gal(Ω/E)) (u : n → B), R g • u = pointTwist lam x e ρ g • u) ∧
      ∀ g : Gal(Ω/E), reduceModPow ℓ M ρ g = 1 →
        R g = algebraMap O' B (MvPolynomial.eval x (universalChar lam g)) • 1 :=
    exists_monoidHom_smul_eq_pointTwist_smul lam e hx_pow
  obtain ⟨hz_cocycle, -, -, hz_lc⟩ := mem_selmerModule_iff.1 hz
  have hc (g g' : Gal(Ω/E)) : z (g * g') = z g + R g • z g' := by rw [hR_smul, hz_cocycle]
  have h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaAbove S₀ᶜ → R g = 1 := by
    have h_near : ∀ᶠ g : Gal(Ω/E) in nhds 1, ∀ u : J, lam u g = lam u 1 :=
      Filter.eventually_all.2 fun u ↦ (hp.isAuxPrimeDataAt u u.2).isLocallyConstant.eventually_eq 1
    filter_upwards [h_near] with g hg hg_inertia
    simp [hR_scalar g (h_unr g hg_inertia), eval_universalChar, hg]
  have h_pow (g : Gal(Ω/E)) (hg : g ∈ inertiaAbove S₀ᶜ) : affineAction hc g ^ (ℓ ^ N) = 1 :=
    affineAction_pow_eq_one hc (hR_scalar g (h_unr g hg))
      (h_sum (dvd_eval_universalChar_sub_one lam hx_dvd g))
  obtain ⟨hv_off, -, -, hv_star_off⟩ := hp.auxiliary v v.property
  -- Tame inertia at `v` or at its conjugate, both off `S₀`, gives the relation for `R`.
  simpa only [sub_smul, one_smul, hR_smul] using
    sub_one_smul_eq_of_isAuxPrimeDataAt hc hz_lc h_open h_pow (hp.isAuxPrimeDataAt v v.property)
      hv_off hv_star_off b

namespace IsTiedPrimes

section SelmerOnLine

variable [ThePrime ℓ] (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0) (i : ι)
  (h_unr : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1)
  (h_triv_of_V : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M ρ g = 1) {O' : Type} [CommRing O']
  (e : O →+* O') {y : O'}
  (h_geom_sum : ∀ α : O', y ∣ α - 1 → (ℓ ^ M : O') ∣ ∑ j ∈ range (ℓ ^ N), α ^ j)

include hp hN h_unr h_triv_of_V h_geom_sum

omit [NumberField.IsCMField E] [ThePrime ℓ] hp hN h_unr h_triv_of_V h_geom_sum in
/-- An element `g` acting trivially on `ρ` modulo `ℓ ^ M` fixes every vector over `QuotSpan (ℓ ^ M)`
after base change along `e : O →+* O'`. -/
private lemma map_smul_eq_self_of_reduceModPow_eq_one {g : Gal(Ω/E)}
    (hg : reduceModPow ℓ M ρ g = 1) (u : n → QuotSpan (ℓ ^ M : O')) :
    (ρ g).map e • u = u := by
  simpa using map_smul_eq_of_reduceModPow_eq (hg.trans (map_one _).symm) e u

omit h_triv_of_V in
/-- Under the assumptions of `frob_sub_one_smul_tie_eq_zero_of_selmerOnLine` (without the
hypothesis `h_triv_of_V` at `V i`), for `z ∈ selmerOnLine ℓ M ρ P₀ J d i e y S L` and a prime
`v ∈ J` (with `y = 0` if `v = P₀`), the Frobenius operator `(1 + y) • (ρ φ_w).map e - 1` maps
`z γ_w` to `(e (s_v) * y) • z φ_w`. -/
private lemma frob_sub_one_smul_tameGenerator_eq_of_selmerOnLine
    {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {z : Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')}
    (hz : z ∈ selmerOnLine ℓ M ρ P₀ J d i e y S L) (v : J)
    (hy_zero_of_eq_first : ↑v = P₀ → y = 0) (b : Bool) :
    ((1 + y) • (ρ (idOrConjInv b (d v).1.frob)).map e - 1) •
        z (idOrConjInv b (d v).1.tameGenerator) =
      (e ((d v).2 i) * y) • z (idOrConjInv b (d v).1.frob) := by
  let x (w : J) : O' := e (lineDirection P₀ J d i w) * y
  let lam (w : J) : Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N)) := (d w).1.character
  let φ : Gal(Ω/E) := idOrConjInv b (d v).1.frob
  let γ : Gal(Ω/E) := idOrConjInv b (d v).1.tameGenerator
  -- We have `ψ_x(γ) = 1 + s y` and `ψ_x(φ) = 1 + y`. At the first prime `y = 0`, and both values
  -- are `1`.
  obtain ⟨hψγ, hψφ⟩ : MvPolynomial.eval x (universalChar lam γ) = 1 + e ((d v).2 i) * y ∧
      MvPolynomial.eval x (universalChar lam φ) = 1 + y := by
    by_cases hvP : ↑v = P₀
    · simp [universalChar, x, hy_zero_of_eq_first hvP]
    · simp [γ, φ, lam, hp.universalChar_tame_gen hN v, hp.universalChar_frob hN v.property hvP,
        x, lineDirection, hvP]
  obtain ⟨hv_off, -, -, hv_star_off⟩ := hp.auxiliary v v.property
  have hγ : reduceModPow ℓ M ρ γ = 1 :=
    have hd : IsAuxPrimeDataAt (placesDividing E ℓ) v (d v).1 := hp.isAuxPrimeDataAt v v.property
    h_unr γ (idOrConjInv_mem_inertiaAbove hd.isPlaceOver hd.tame_gen.left
      ⟨hv_off, hv_star_off⟩ b)
  have hγ_act (u : n → QuotSpan (ℓ ^ M : O')) :
      pointTwist lam x e ρ γ • u = (1 + e ((d v).2 i) * y) • u := by
    rw [pointTwist, hψγ, smul_assoc, map_smul_eq_self_of_reduceModPow_eq_one e hγ u]
  have hφ_twist : pointTwist lam x e ρ φ = (1 + y) • (ρ φ).map e := by rw [pointTwist, hψφ]
  have h_eq : (pointTwist lam x e ρ φ - 1) • z γ = (pointTwist lam x e ρ γ - 1) • z φ :=
    hp.frob_sub_one_smul_eq h_unr e h_geom_sum (fun w : J ↦ dvd_mul_left y _) hz v b
  simpa [hφ_twist, sub_smul, hγ_act, add_smul] using h_eq

omit [ThePrime ℓ] hN h_unr h_geom_sum in
/-- For a prime `v ∈ J` with slope `s = (d v).2 i`, the operator `e(s) ((1 + y) e(ρ(φ_w)) - 1)`
acts on any vector modulo `ℓ ^ M` as multiplication by `e(s) * y`: if `s ≠ 0`, then `φ_w` lies in
`V i` and hence `ρ(φ_w) ≡ 1` modulo `ℓ ^ M`. -/
private lemma slope_mul_smul_eq_smul_frob_sub_one_smul (v : J) (b : Bool)
    (u : n → QuotSpan (ℓ ^ M : O')) :
    (e ((d v).2 i) * y) • u =
      e ((d v).2 i) • (((1 + y) • (ρ (idOrConjInv b (d v).1.frob)).map e - 1) • u) := by
  by_cases hs : (d v).2 i = 0
  · simp [hs]
  · have hφ : (ρ (idOrConjInv b (d v).1.frob)).map e • u = u :=
      map_smul_eq_self_of_reduceModPow_eq_one e
        (h_triv_of_V _ (hp.apply_idOrConjInv_of_slope_ne_zero v.property hs b)) u
    simp [sub_smul, add_smul, mul_smul, hφ]

/-- Let `J` be a finite set of primes of the CM field `E` that lie, with their conjugates, outside
`S₀`. Let `d` attach to each `v ∈ J` a Frobenius element `φ_v`, a tame generator `γ_v` of inertia, a
character `λ_v` to `ℤ / ℓ ^ N` and a slope `s_v = (d v).2 i` in `O` for the index `i : ι`. The
hypothesis `hp` (`IsTiedPrimes`) says this, and further that `P₀ ∈ J` is a first prime, that for
`v ≠ P₀` the value `λ_u(φ_v)` is `1` for `u = P₀` and `0` otherwise, and that the property `V i`
holds at `φ_v` and its conjugate inverse if `s_v ≠ 0`.

Let `ρ` modulo `ℓ ^ M` be trivial on inertia outside `S₀` and at the elements with the property
`V i`, and let `∑ j < ℓ ^ N, α ^ j` vanish modulo `ℓ ^ M` whenever `α ≡ 1` modulo `y`. Let `z` be a
locally constant cocycle for the twist of `ρ` at the point `x_{P₀} = y`, `x_v = e(s_v) y`,
unramified outside `S` and obeying the linear relations `L` (`selmerOnLine`). Then the matrix
`(1 + y) e(ρ(φ_w)) - 1` kills `z(γ_w) - e(s_v) z(φ_w)`. Here `w` is a prime `v` of `J` (`b = true`)
or its conjugate (`b = false`), where `φ_w`, `γ_w` are `φ_v`, `γ_v` or their conjugate inverses
(`idOrConjInv`), and `v` may be `P₀` only if `y = 0`. -/
lemma frob_sub_one_smul_tie_eq_zero_of_selmerOnLine
    {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {z : Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')}
    (hz : z ∈ selmerOnLine ℓ M ρ P₀ J d i e y S L) (v : J)
    (hy_zero_of_eq_first : ↑v = P₀ → y = 0) (b : Bool) :
    ((1 + y) • (ρ (idOrConjInv b (d v).1.frob)).map e - 1) •
      (z (idOrConjInv b (d v).1.tameGenerator) - e ((d v).2 i) • z (idOrConjInv b (d v).1.frob)) =
        0 := by
  let φ : Gal(Ω/E) := idOrConjInv b (d v).1.frob
  let γ : Gal(Ω/E) := idOrConjInv b (d v).1.tameGenerator
  let Φ : Matrix n n O' := (1 + y) • (ρ φ).map e
  have h_commute : (Φ - 1) • z γ = (e ((d v).2 i) * y) • z φ :=
    hp.frob_sub_one_smul_tameGenerator_eq_of_selmerOnLine hN i h_unr e h_geom_sum hz v
      hy_zero_of_eq_first b
  -- Moreover `s (φ - 1)` acts on `z φ` as `s y`, as `γ - 1` does: if `s ≠ 0` then `ρ(φ) ≡ 1`
  -- modulo `ℓ ^ M`.
  have h_slope : (e ((d v).2 i) * y) • z φ = e ((d v).2 i) • (Φ - 1) • z φ :=
    slope_mul_smul_eq_smul_frob_sub_one_smul hp i h_triv_of_V e v b (z φ)
  change (Φ - 1) • (z γ - e ((d v).2 i) • z φ) = 0
  rw [smul_sub, h_commute, smul_comm, h_slope, sub_self]

omit [ThePrime ℓ] hp hN h_unr h_triv_of_V h_geom_sum in
/-- The linear map sending a cocycle `z` to `z(γ_w) - e(s_v) z(φ_w)` at `p = (v, b) : I × Bool`,
where `φ_w`, `γ_w` are the Frobenius and tame generator at `v` or their conjugate inverses. -/
private abbrev tieMap {q : ℕ} {I : Finset (FinPlace E)}
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (e : O →+* O')
    (B : Type) [AddCommGroup B] [Module O' B] (p : I × Bool) :
    (Gal(Ω/E) → n → B) →ₗ[O'] n → B :=
  LinearMap.proj (idOrConjInv p.2 (d p.1).1.tameGenerator) -
    e ((d p.1).2 i) • LinearMap.proj (idOrConjInv p.2 (d p.1).1.frob)

omit [ThePrime ℓ] hp hN h_unr h_triv_of_V h_geom_sum in
/-- Cocycles in `selmerModule ρ' S (mapRel e '' L) B` that lie in the kernel of `tieMap d i e B p`
for every `p : I × Bool` obey the additional linear relations `tieRelations I d i`. -/
private lemma selmerModule_inf_iInf_ker_tieMap_le {q : ℕ} {ρ' : Gal(Ω/E) → Matrix n n O'}
    {B : Type} [AddCommGroup B] [Module O' B] (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) (I : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (e : O →+* O') :
    selmerModule ρ' S (mapRel e '' L) B ⊓ ⨅ p : I × Bool, (tieMap d i e B p).ker ≤
      selmerModule ρ' S (mapRel e '' (L ∪ tieRelations I d i)) B := by
  rintro z ⟨hz, hz_tie⟩
  obtain ⟨h_cocycle, h_unram, hL, h_lc⟩ := mem_selmerModule_iff.1 hz
  refine mem_selmerModule_iff.2 ⟨h_cocycle, h_unram, mem_obeying.2 ?_, h_lc⟩
  rintro _ ⟨f, hf | ⟨p, rfl⟩, rfl⟩
  · exact mem_obeying.1 hL _ ⟨f, hf, rfl⟩
  · simpa [tieMap, mapRel, Finsupp.mapRange_sub', Matrix.map_smul'] using
      (Submodule.mem_iInf _).1 hz_tie p

/-- Let `J` be a finite set of primes of the CM field `E` that lie, with their conjugates, outside
`S₀`. Let `d` attach to each `v ∈ J` a Frobenius element `φ_v`, a tame generator `γ_v` of inertia, a
character to `ℤ / ℓ ^ N` and a slope `s_v = (d v).2 i` in `O` for the index `i : ι`. The hypothesis
`hp` (`IsTiedPrimes`) says this, singles out a first prime `P₀ ∈ J` with Frobenius element in `W`,
fixes the values of the characters at the `φ_v` with `v ≠ P₀`, and gives the property `V i` at `φ_v`
and its conjugate inverse if `s_v ≠ 0`.

Let `ρ` modulo `ℓ ^ M` be trivial on inertia outside `S₀` and at the elements with the property
`V i`, and let `∑ j < ℓ ^ N, α ^ j` vanish modulo `ℓ ^ M` whenever `α ≡ 1` modulo `y`. Consider the
locally constant cocycles `z` for the twist of `ρ` at the point `x_{P₀} = y`, `x_v = e(s_v) y`,
unramified outside `S` and obeying the linear relations `L` (`selmerOnLine`). Let `I ⊆ J` contain
`P₀` only if `y = 0`, and let `w` run over the primes `v` of `I` and their conjugates, where `φ_w`,
`γ_w` are `φ_v`, `γ_v` or conjugate inverses (`idOrConjInv`). The quotient by the cocycles with
`z(γ_w) = e(s_v) z(φ_w)` for all `w` (`tieRelations`) has length (`relLength`) at most the sum of
the lengths of the kernels of the `(1 + y) e(ρ(φ_w)) - 1` on `(O' / ℓ ^ M) ^ n`. -/
lemma relLength_tied_le_sum_ker
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
    {I : Finset (FinPlace E)} (hI : I ⊆ J) (hy_zero_of_first_mem : P₀ ∈ I → y = 0) :
    relLength (selmerOnLine ℓ M ρ P₀ J d i e y S L)
        (selmerOnLine ℓ M ρ P₀ J d i e y S (L ∪ tieRelations I d i)) ≤
      ∑ v : I, ∑ b : Bool, length O' (LinearMap.ker
        (((1 + y) • (ρ (idOrConjInv b (d v).1.frob)).map e - 1) • 1 :
          End O' (n → QuotSpan (ℓ ^ M : O')))) := by
  let B : Type := QuotSpan (ℓ ^ M : O')
  let Sel (L' : Set (Gal(Ω/E) →₀ Matrix n n O)) : Submodule O' (Gal(Ω/E) → n → B) :=
    selmerOnLine ℓ M ρ P₀ J d i e y S L'
  let tie : I × Bool → (Gal(Ω/E) → n → B) →ₗ[O'] n → B := tieMap d i e B
  have h_tied : Sel L ⊓ ⨅ p, (tie p).ker ≤ Sel (L ∪ tieRelations I d i) :=
    selmerModule_inf_iInf_ker_tieMap_le S L I d i e
  calc
    relLength (Sel L) (Sel (L ∪ tieRelations I d i)) ≤ relLength (Sel L) (⨅ p, (tie p).ker) :=
      relLength_anti_right_of_inf_le h_tied
    _ ≤ ∑ p : I × Bool, relLength (Sel L) (tie p).ker := relLength_iInf_le _ _
    _ = ∑ v : I, ∑ b : Bool, relLength (Sel L) (tie (v, b)).ker := Fintype.sum_prod_type _
    _ ≤ _ := sum_le_sum fun v _ ↦ sum_le_sum fun b _ ↦ by
      -- The image of `Sel L` under `tie (v, b)` lies in the kernel.
      have hy_zero_of_eq_first (h_first : ↑v = P₀) : y = 0 :=
        hy_zero_of_first_mem (by simp [← h_first])
      rw [relLength_ker]
      refine length_mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hp.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine hN i h_unr h_triv_of_V e h_geom_sum hz
        ⟨v, hI v.property⟩ hy_zero_of_eq_first b

open scoped Classical in
/-- Let `J` be a finite set of primes of the CM field `E` that lie, with their conjugates, outside
`S₀`. Let `d` attach to each `v ∈ J` a Frobenius element `φ_v`, a tame generator `γ_v` of inertia, a
character to `ℤ / ℓ ^ N` and a slope `s_v = (d v).2 i` in `O` for the index `i : ι`. The hypothesis
`hp` (`IsTiedPrimes`) says this, singles out a first prime `P₀ ∈ J` with Frobenius element in `W`,
fixes the values of the characters at the `φ_v` with `v ≠ P₀`, and gives the property `V i` at `φ_v`
and its conjugate inverse if `s_v ≠ 0`.

Let `ρ` modulo `ℓ ^ M` be trivial on inertia outside `S₀` and at the elements with the property
`V i`, and let `∑ j < ℓ ^ N, α ^ j` vanish modulo `ℓ ^ M` whenever `α ≡ 1` modulo `y`. Consider the
locally constant cocycles `z` for the twist of `ρ` at the point `x_{P₀} = y`, `x_v = e(s_v) y`,
unramified outside `S` and obeying the linear relations `L` (`selmerOnLine`). Adding the ties
`z(γ_w) = e(s_v) z(φ_w)` for `w` a prime `v ≠ P₀` of `J` or its conjugate (`tieRelations`) lowers
the length by at most the normalised valuation `addVal` of `tiePolynomial ρ (J.erase P₀) d`, with
coefficients mapped by `e`, evaluated at `y`. -/
lemma relLength_tied_le [DVR O']
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    relLength (selmerOnLine ℓ M ρ P₀ J d i e y S L)
        (selmerOnLine ℓ M ρ P₀ J d i e y S (L ∪ tieRelations (J.erase P₀) d i)) ≤
      addVal O' ((tiePolynomial ρ (J.erase P₀) d).eval₂ e y) := by
  let Φ (v : J.erase P₀) (b : Bool) : Matrix n n O' :=
    (1 + y) • (ρ (idOrConjInv b (d v).1.frob)).map e - 1
  calc
    _ ≤ ∑ v, ∑ b, length O' (LinearMap.ker (Φ v b • 1 : End O' (n → QuotSpan (ℓ ^ M : O')))) :=
      hp.relLength_tied_le_sum_ker hN i h_unr h_triv_of_V e h_geom_sum S L (J.erase_subset P₀)
        fun h ↦ absurd h (J.notMem_erase P₀)
    _ ≤ ∑ v, ∑ b, addVal O' (Φ v b).det :=
      sum_le_sum fun v _ ↦ sum_le_sum fun b _ ↦ length_ker_le_addVal_det (Φ v b) _
    _ = addVal O' ((tiePolynomial ρ (J.erase P₀) d).eval₂ e y) := by
      simp only [tiePolynomial, eval₂_finsetProd, eval₂_shiftedDet, addVal_prod,
        Fintype.sum_prod_type, Φ]

end SelmerOnLine

end IsTiedPrimes

/-- Release of the first prime. Let `J` be a finite set of primes of the CM field `E` that lie, with
their conjugates, outside `S₀`. Let `d` attach to each `v ∈ J` a Frobenius element, a tame generator
of inertia, a character to `ℤ / ℓ ^ N` and a slope `(d v).2 i` in `O` for the index `i : ι`. The
hypothesis `hp` (`IsTiedPrimes`) says this, singles out a first prime `P₀ ∈ J` of slope `0` with
Frobenius element `φ₀` in `W`, and gives the property `V i` at the Frobenius elements of the primes
with nonzero slope.

Let `ρ` modulo `ℓ ^ M` be trivial on inertia outside `S₀` and at the elements with the property
`V i`, let `M ≤ N`, and let `φ₀` and its conjugate inverse `φ₀^{-c}` (`idOrConjInv`) act modulo
`ℓ ^ M` as `g₀` and `g₀^{-c}`. Consider the locally constant cocycles `z` for `ρ` in
`(O / ℓ ^ M) ^ n`, unramified outside `S` and obeying the linear relations `L` (`selmerModule`). The
relations `tieRelations {P₀} d i` say `z(γ₀) = 0 = z(γ₀^{-c})` for the tame generator `γ₀` at `P₀`.
Adding them lowers the length by at most `∑ v(det (ρ(g) - 1))`, over `g = g₀, g₀^{-c}` (`relLength`
is the length of the quotient, `v = addVal` the normalised valuation). -/
lemma IsTiedPrimes.relLength_tieRelations_le_sum_addVal_det [ThePrime ℓ] [DVR O]
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    (i : ι) (h_unr : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1)
    (h_triv_of_V : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M ρ g = 1) (hMN : M ≤ N) {g₀ : Gal(Ω/E)}
    (h_frob_first : ∀ b : Bool, reduceModPow ℓ M ρ (idOrConjInv b (d P₀).1.frob) =
      reduceModPow ℓ M ρ (idOrConjInv b g₀))
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    relLength (selmerModule ρ S L (QuotSpan (ℓ ^ M : O)))
        (selmerModule ρ S (L ∪ tieRelations {P₀} d i) (QuotSpan (ℓ ^ M : O))) ≤
      ∑ b : Bool, addVal O (ρ (idOrConjInv b g₀) - 1).det := by
  have h_geom_sum (α : O) (hα : 0 ∣ α - 1) : (ℓ ^ M : O) ∣ ∑ j ∈ range (ℓ ^ N), α ^ j := by
    obtain rfl : α = 1 := sub_eq_zero.1 (zero_dvd_iff.1 hα)
    simpa using pow_dvd_pow (ℓ : O) hMN
  let K (A : Matrix n n O) : Submodule O (n → QuotSpan (ℓ ^ M : O)) :=
    LinearMap.ker ((A - 1) • 1 : End O (n → QuotSpan (ℓ ^ M : O)))
  let Φ (b : Bool) : Matrix n n O :=
    (1 + 0 : O) • (ρ (idOrConjInv b (d P₀).1.frob)).map (RingHom.id O)
  have h_ker (b : Bool) : K (Φ b) = K (ρ (idOrConjInv b g₀)) := by
    ext u
    have h_eq : Φ b • u = ρ (idOrConjInv b g₀) • u := by
      simpa [Φ] using map_smul_eq_of_reduceModPow_eq (h_frob_first b) (RingHom.id O) u
    simp [K, sub_smul, h_eq]
  calc
    _ ≤ ∑ b : Bool, length O (K (Φ b)) := by
      -- At `y = 0`, where the point of the line is `0`, the two tie maps take their values in the
      -- kernels of `ρ(φ₀) - 1` and `ρ(φ₀^{-c}) - 1`.
      simpa [K, Φ, selmerOnLine_zero] using
        hp.relLength_tied_le_sum_ker hN i h_unr h_triv_of_V (RingHom.id O) h_geom_sum S L
          (singleton_subset_iff.2 hp.first_mem) fun _ ↦ rfl
    _ = ∑ b : Bool, length O (K (ρ (idOrConjInv b g₀))) :=
      sum_congr rfl fun b _ ↦ by rw [h_ker]
    _ ≤ _ := sum_le_sum fun b _ ↦ length_ker_le_addVal_det _ _

end Line

end New.Selmer

end
