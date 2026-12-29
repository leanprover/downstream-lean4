module

import Mathlib.Topology.Algebra.Group.Units
public import Lib.SiegelWeil.SingularForms.UnimodularCoefficients
public import Lib.Adelic.Witt.WittTheorem
import Lib.Adelic.Unitary.RationalPoints
import Lib.Adelic.Unitary.WeakApproximation
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic

/-!
# Strong approximation and constancy of automorphic functions in equal rank

This file proves that an automorphic function on a unitary group with a hyperbolic plane is constant
under level and torus hypotheses. This is the step that makes the period of a theta lift between
spaces of equal rank a constant. Strong approximation gives invariance under two opposite unipotent
radicals, Witt's theorem reaches the rational points of the Levi factor, and weak approximation
with the Iwasawa decomposition gives all points. `New.Exchange.IsAutFunction W D` says that `D` is
continuous on the adelic unitary group of `W` and left invariant under rational points, and
`H : W.Splitting W₀ Unit` splits off a hyperbolic plane.

## Main definitions and results

* `New.Exchange.IsAutFunction.apply_eq_apply_one`: an automorphic function on a unitary group with a
  hyperbolic plane is constant if it is right invariant under `Gf.supportedOn n S` for a nonempty
  set `S` of finite places, has level `stdLevel` away from `S`, and satisfies a hypothesis on the
  torus of the plane.
* `New.Exchange.exists_torus_mul_rational_fixes`: if `D` is left invariant under the radical
  elements of every splitting of a hyperbolic plane off `W` with complement `W₀`, then for each set
  `R` of finite places and each rational point `γ` of `W₀` it is left invariant under the components
  on `R ∪ R̄` (`closurePart R`) of a Levi element with `W₀`-block `γ`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.Splitting.levi`: The homomorphism GL_p(𝔸) × G(V₀) → G(V) sending (m, g₀) to the element
  with k ↦ km, ι ↦ ιg₀, l ↦ l m*⁻¹.
* `New.Space.Splitting.radicalElement`: `P.radicalElement 0 b`, written `n(b)`, is the unipotent
  element with k ↦ k and l ↦ l − k(½ȷ⁻¹(b + b*)), where ȷ is the purely imaginary element of
  `WeilData E`.

## Relation to the literature

A weak substitute for strong approximation for special unitary groups. Only the constancy of a
continuous function `D` on the adelic points of the full unitary group is proved, under three
hypotheses. First, `D` is left invariant under the rational points. Second, for a nonempty set `S`
of finite places, `D` is right invariant under the points supported on `S` and the complex
conjugates of its places, and under the integral finite adelic points that are trivial on `S`.
Third, for a splitting of a hyperbolic plane: if `D` is left invariant under the unipotent radical
of the parabolic subgroup fixing the isotropic line, then the values of `D` on the Levi subgroup
`GL₁ × G(W₀)`, with `W₀` the complement of the plane, do not depend on the `GL₁` component.

Source: M. Kneser, Starke Approximation in algebraischen Gruppen I, J. reine angew. Math. 218
(1965); G. Shimura, Arithmetic of unitary groups, Ann. of Math. 79 (1964); survey A. Rapinchuk, MSRI
Publ. 61 (2014).
-/

@[expose] public section

section EqualRankConstant

namespace New.Exchange

open Matrix WeilData Space Splitting G Gf MulAction Set

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {s₀ : m → ℤˣ} {W : Space E n s} {W₀ : Space E m s₀}
  (H : W.Splitting W₀ Unit)

/-- For a quasi-reflection `ρ` of `W₀` given by a vector `v` and a unit `σ` with
`σ + σ̄ = ⟨v, v⟩`, there is a product `u` of three radical elements (two in the opposite radical
`H.symm` and one in `H`) that acts on the isotropic line of `H` by `-j * σ` and has `W₀`-block
`W₀.ratEmbed ρ`. -/
private lemma exists_radical_prod_actsOnFrame_quasiReflection (v : m → E) (σ : Eˣ)
    (hσ : σ + star (σ : E) = star v ⬝ᵥ W₀.J *ᵥ v) :
    ∃ (c₁ : Matrix m Unit (𝔸 E)) (z₁ z₂ : Matrix Unit Unit (𝔸 E))
      (c₃ : Matrix m Unit (𝔸 E)) (z₃ : Matrix Unit Unit (𝔸 E)),
      let u : G E s :=
        H.symm.radicalElement c₁ z₁ * H.radicalElement 0 z₂ * H.symm.radicalElement c₃ z₃
      H.ActsOnFrame u (toAdele (-j * σ : E) • 1) ∧
        H.iCoord * (u.adeleMatrix * H.iAdelic) =
          (W₀.ratEmbed (quasiReflection W₀.conjTranspose_J W₀.isUnit_J v σ hσ)).adeleMatrix := by
  let ρ : U W₀.J := quasiReflection W₀.conjTranspose_J W₀.isUnit_J v σ hσ
  let c : Matrix m Unit (𝔸 E) := W₀.x⁻¹.val * (replicateCol Unit v).map toAdele
  have hc : cᴴ * (stdForm E s₀ * c) = toAdele (σ + star ↑σ : E) • 1 := by
    refine Matrix.ext fun () () ↦ ?_
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hσ,
      ← stdForm_vecAtPoint]
    rfl
  -- `M x` lies in the opposite radical; `j` is the purely imaginary element of `WeilData E`.
  let M (x : E) : G E s := H.symm.radicalElement (toAdele x • c)
    (toAdele (-j * x * (j * σ + 1)) • 1)
  refine ⟨toAdele (σ : E)⁻¹ • c, toAdele (-j * (σ : E)⁻¹ * (j * (σ : E) + 1)) • 1, 1,
    toAdele (j : E) • c, toAdele (-j * j * (j * (σ : E) + 1)) • 1, ?_⟩
  let u : G E s := M σ⁻¹ * H.radicalElement 0 1 * M j
  have h_reflection : (W₀.ratEmbed ρ).adeleMatrix = 1 - toAdele (σ : E)⁻¹ •
    (c * (cᴴ * stdForm E s₀)) := by
    simp [c, ρ, quasiReflection, Matrix.map_sub, map_smul', vecMulVec_eq Unit, W₀.map_J,
      replicateRow_vecMul, adeleMatrix_ratEmbed, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  -- Associating to the right applies each radical factor to a column in turn.
  change H.ActsOnFrame u (toAdele (-j * σ : E) • 1) ∧
    H.iCoord * (u.adeleMatrix * H.iAdelic) = (W₀.ratEmbed ρ).adeleMatrix
  constructor <;> simp only [ActsOnFrame, u, adeleMatrix_mul, Matrix.mul_assoc]
  all_goals simp only [radicalElement, symm_iAdelic, Matrix.mul_smul, symm_lCoord, smul_mul,
    Matrix.mul_assoc, symm_kAdelic, conjTranspose_smul, star_toAdele, symm_iCoord, neg_mul,
    map_neg, map_mul, map_add, map_one, neg_smul, conjTranspose_neg, star_mul', star_j, star_add,
    star_one, conjTranspose_one, neg_neg, smul_add, smul_neg, smul_smul, hc, Matrix.mul_add,
    Matrix.mul_neg, Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul, star_inv₀,
    adeleMatrix_ofMatrix, Matrix.mul_zero, Matrix.zero_mul, sub_zero, conjTranspose_zero,
    add_zero, mul_neg, Matrix.sub_mul, Matrix.one_mul, kCoord_mul_kAdelic, iCoord_mul_kAdelic,
    smul_zero, neg_zero, Matrix.mul_sub, lCoord_mul_kAdelic, lCoord_mul_iAdelic_mul,
    lCoord_mul_lAdelic, kCoord_mul_iAdelic_mul, iCoord_mul_iAdelic_mul, kCoord_mul_lAdelic,
    iCoord_mul_lAdelic, kCoord_mul_iAdelic, iCoord_mul_iAdelic, mul_one, lCoord_mul_iAdelic,
    lCoord_mul_lAdelic_mul, kCoord_mul_lAdelic_mul, iCoord_mul_lAdelic_mul, mul_zero,
    kCoord_mul_kAdelic_mul, iCoord_mul_kAdelic_mul, zero_sub, neg_add_rev, h_reflection, M]
  -- Compare coefficients in `E`, clearing the local facts that slow the automation down.
  all_goals
    clear * -
    match_scalars
  all_goals simp only [← map_mul, ← map_add, ← map_neg, ← map_sub, ← map_one toAdele,
    (toAdele (E := E)).injective.eq_iff, map_eq_zero_iff _ (toAdele (E := E)).injective]
  all_goals grind [σ.ne_zero, star_eq_zero]

section RadicalInvariant

variable {D : G E s → ℂ}
  (h_rad : ∀ (H' : W.Splitting W₀ Unit) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
    (g : G E s), D (H'.radicalElement c z * g) = D g)
  (R : Set (FinPlace E))

include h_rad

/-- Let `D` be left invariant under the radical elements `H'.radicalElement c z` of every splitting
`H'` of a hyperbolic plane off `W` with complement `W₀`, and let `R` be a set of finite places. For
each quasi-reflection `ρ` of `W₀`, given by a vector `v` and a unit `σ` with `σ + σ̄ = ⟨v, v⟩`,
there is a torus element `a` such that `D` is left invariant under the components on `R ∪ R̄`
(`closurePart R`) of the Levi element `H.levi (a, ρ)`. -/
lemma exists_torus_mul_quasiReflection_fixes (v : m → E) (σ : Eˣ)
    (hσ : σ + star (σ : E) = star v ⬝ᵥ W₀.J *ᵥ v) :
    ∃ a : GL Unit (𝔸 E), ∀ g : G E s,
      D (closurePart R (H.levi (a,
        W₀.ratEmbed (quasiReflection W₀.conjTranspose_J W₀.isUnit_J v σ hσ))) * g)
        = D g := by
  -- A product of three radical points has such a Levi component.
  obtain ⟨c₁, z₁, z₂, c₃, z₃, h_line, h_block⟩ :=
    exists_radical_prod_actsOnFrame_quasiReflection H v σ hσ
  -- The line gives the radical–Levi factorisation. The block identifies the Levi component.
  obtain ⟨c', z', t, x, h_eq, -, hx⟩ := H.exists_eq_radicalElement_mul_levi h_line
  obtain rfl : x = W₀.ratEmbed (quasiReflection W₀.conjTranspose_J W₀.isUnit_J v σ hσ) :=
    ext_adeleMatrix (hx.trans h_block)
  refine ⟨t, fun g ↦ ?_⟩
  -- Cut `h_eq` to `R`: cut points of the radicals are points of the radicals, which fix `D`.
  have h_fix : D (closurePart R (H.symm.radicalElement c₁ z₁ * H.radicalElement 0 z₂ *
      H.symm.radicalElement c₃ z₃) * g) = D g := by
    simp [closurePart_radicalElement, h_rad, mul_assoc]
  simpa [h_eq, closurePart_radicalElement, h_rad, mul_assoc] using h_fix

/-- Let `D` be left invariant under the radical elements of every splitting of a hyperbolic plane
off `W` with complement `W₀`. Then for each set `R` of finite places and each rational point `γ` of
`W₀` it is left invariant under the components on `R ∪ R̄` (`closurePart R`) of a Levi element with
`W₀`-block `γ`. -/
lemma exists_torus_mul_rational_fixes (γ : U W₀.J) :
    ∃ a : GL Unit (𝔸 E), ∀ g : G E s, D (closurePart R (H.levi (a, W₀.ratEmbed γ)) * g) = D g := by
  -- `Γ` is the group of all rational points of `W₀` with this property: those that lift to an
  -- element of the Levi group whose components on `R ∪ R̄` stabilise `D` under left translation.
  let fixing : Subgroup (GL Unit (𝔸 E) × G E s₀) :=
    ((stabilizer (G E s)ᵈᵐᵃ D).unop.comap (closurePart R)).comap H.levi
  let Γ : Subgroup (U W₀.J) := (fixing.map (MonoidHom.snd ..)).comap W₀.ratEmbed
  have mem_Γ (δ : U W₀.J) : δ ∈ Γ ↔ ∃ a : GL Unit (𝔸 E), ∀ g : G E s,
      D (closurePart R (H.levi (a, W₀.ratEmbed δ)) * g) = D g := by
    -- By definition, lying in the stabiliser means fixing `D` as a function.
    constructor
    · rintro ⟨⟨a, x⟩, ha, rfl : x = _⟩
      exact ⟨a, congr_fun ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨(a, _), funext ha, rfl⟩
  -- It contains all quasi-reflections.
  have hΓ (v : m → E) (σ : Eˣ) (hσ : σ + star (σ : E) = star v ⬝ᵥ W₀.J *ᵥ v) :
      quasiReflection W₀.conjTranspose_J W₀.isUnit_J v σ hσ ∈ Γ :=
    (mem_Γ _).2 (exists_torus_mul_quasiReflection_fixes H h_rad R v σ hσ)
  -- Witt's theorem for the frames `1` and `γ` gives `γ' ∈ Γ` with `γ' * 1 = γ`.
  obtain ⟨γ', hγ'Γ, hγ⟩ :=
    witt_of_quasiReflection_mem exists_isUnit_sub_star W₀.conjTranspose_J (by simp)
      (X := (1 : Matrix m m E)) (Y := γ.val.val) ⟨1, one_mul 1⟩ ⟨γ.val.inv, γ.val.inv_val⟩
      (by simp [show γ.val.valᴴ * _ * _ = _ from mem_unitaryGroupOf_iff.1 γ.property]) Γ hΓ
  obtain rfl : γ = γ' := Subtype.ext (Units.ext (by simp [← hγ]))
  exact (mem_Γ γ).1 hγ'Γ

end RadicalInvariant

/-- If `D` is an automorphic function on `W` right invariant under the elements supported on
`S ∪ S̄` for a nonempty set `S` of finite places, then `D` is left invariant under the unipotent
radical of any splitting `H' : W.Splitting W₀ Unit`. -/
private lemma IsAutFunction.apply_radicalElement_mul {S : Set (FinPlace E)}
    {D : G E s → ℂ} (hD : IsAutFunction W D) (hS : S.Nonempty)
    (h_on : HasLevel D (Gf.supportedOn n S)) (H' : W.Splitting W₀ Unit)
    (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E)) (g : G E s) :
    D (H'.radicalElement c z * g) = D g := by
  -- First, `D` takes the same value at points that agree off `S ∪ S̄`.
  have h_agree (a b : G E s) (hab : a.adeleMatrix =
      idemAdele S.conjClosure • a.adeleMatrix + (1 - idemAdele S.conjClosure) • b.adeleMatrix) :
        D a = D b := by
    rw [show a = b * closurePart S (b⁻¹ * a) from ext_adeleMatrix
      (by simpa [-map_mul, ← mul_assoc, ← adeleMatrix_mul b, Matrix.mul_add])]
    exact h_on _ componentOn_mem_supportedOn b
  -- In the radical of any splitting `H'` the parameters `(W₀.x⁻¹ Y + y, A + a)` are dense, with
  -- `Y`, `A` rational and `y`, `a` supported on `S ∪ S̄`; off `S ∪ S̄` such a point is rational.
  refine ((denseRange_rat_matrix_add (S := S.conjClosure) hS.inl W₀.x).prodMap
      (denseRange_rat_matrix_add (S := S.conjClosure) hS.inl 1)).eq
    (f := fun q ↦ D (H'.radicalElement q.1 q.2 * g)) (fun ⟨⟨Y, y⟩, A, a⟩ ↦ ?_)
    (hD.1.comp (by fun_prop)) continuous_const (c, z)
  refine (h_agree _ _ ?_).trans (hD.2 _ (H'.radicalElement_mem_Gamma Y ⟨A, rfl⟩) g)
  simp [radicalElement, smul_sub, mul_left_comm (idemAdele S.conjClosure), Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc, smul_smul, Matrix.sub_mul]
  module

/-- If `D` is continuous and left invariant under all unipotent radicals of splittings of `W` with
complement `W₀`, and on `H.levi` ignores the torus factor, then `D` takes the value `D 1` on every
element of `H.levi` cut to a finite set `R` of places. -/
private lemma IsAutFunction.apply_closurePart_levi_eq_apply_one {D : G E s → ℂ}
    (hD : IsAutFunction W D)
    (h_rad : ∀ (H' : W.Splitting W₀ Unit) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
      (g : G E s), D (H'.radicalElement c z * g) = D g)
    {F : G E s₀ → ℂ} (hF : ∀ (t : GL Unit (𝔸 E)) (g : G E s₀), D (H.levi (t, g)) = F g)
    {R : Set (FinPlace E)} (hR : R.Finite) (t : GL Unit (𝔸 E)) (x : G E s₀) :
    D (closurePart R (H.levi (t, x))) = D 1 := by
  have h_cut (t : GL Unit (𝔸 E)) (x : G E s₀) :
      closurePart R (H.levi (t, x)) =
        H.levi (cutGL (idemAdele_conjClosure_mul_self (S := R)) t, closurePart R x) :=
    ext_adeleMatrix <| by
      simp [Splitting.levi, cutGL, ← H.sum_frame_mul_coord_eq_one, -coe_units_inv,
        Matrix.add_mul, Matrix.mul_add]
      module
  -- Weak approximation in `W₀`: up to points trivial on `R`, the rational points are dense.
  refine (W₀.weak_approximation hR).induction_on x (isClosed_singleton.preimage (hD.1.comp <| by
    simp only [↓continuous_iff, Splitting.levi, Matrix.mul_assoc, coe_units_inv, inv_subsingleton,
      diagonal_conjTranspose, MonoidHom.mk'_apply, adeleMatrix_closurePart, adeleMatrix_ofMatrix,
      smul_add]; fun_prop))
    fun ⟨⟨_, γ, rfl⟩, k, hk⟩ ↦ ?_
  obtain ⟨a, ha⟩ := exists_torus_mul_rational_fixes H h_rad R γ
  have hk' : componentOn m R k = 1 := eq_of_supportedOn componentOn_mem_supportedOn (one_mem _)
    (by simp +contextual [mem_trivialOn.1 hk])
  -- Both sides of `ha 1` and of the goal are values of `F`, which ignores the torus.
  -- The pre-rule `↓h_cut` applies before `closurePart` is unfolded.
  simpa [hF, ↓h_cut, closurePart, hk', Prod.map] using ha 1

/-- Let `H` split a hyperbolic plane off `W` with complement `W₀`, and let `D` be continuous on the
adelic unitary group of `W` and left invariant under rational points (`IsAutFunction`). Let `S` be a
nonempty set of finite places, and let `D` be right invariant (`HasLevel`) under the points
supported on `S ∪ S̄` (`Gf.supportedOn n S`) and under the integral points (`stdLevel E n`) that are
trivial on `S` (`Gf.trivialOn n S`). If invariance under the radical of `H` makes `D` on the Levi
group independent of the torus, then `D` is constant.

A weak substitute for strong approximation for special unitary groups (Kneser, Platonov): only the
constancy of `D` is concluded, for isotropic `W` and under the hypothesis on the torus. The
approximation inputs of the proof are additive strong approximation in unipotent radicals and weak
approximation in unitary groups. -/
lemma IsAutFunction.apply_eq_apply_one {S : Set (FinPlace E)}
    {D : G E s → ℂ} (hD : IsAutFunction W D) (hS : S.Nonempty)
    (h_on : HasLevel D (Gf.supportedOn n S)) (hK : HasLevel D (stdLevel E n ⊓ Gf.trivialOn n S))
    -- invariance under the radical implies invariance under the torus on the Levi subgroup
    (h_torus : (∀ (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E)) (g : G E s),
        D (H.radicalElement c z * g) = D g) →
      ∃ F : G E s₀ → ℂ, ∀ (t : GL Unit (𝔸 E)) (g : G E s₀), D (H.levi (t, g)) = F g) :
    ∀ g : G E s, D g = D 1 := by
  -- Strong approximation makes `D` left invariant under both radicals. These generate, with the
  -- torus, the rational points of the Levi factor (Witt), also after cutting to a finite set `R` of
  -- places. Weak approximation and the Iwasawa decomposition reduce to such cut Levi elements.
  have h_rad (H' : W.Splitting W₀ Unit) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
      (g : G E s) : D (H'.radicalElement c z * g) = D g :=
    hD.apply_radicalElement_mul hS h_on H' c z g
  obtain ⟨F, hF⟩ := h_torus (h_rad H)
  -- Weak approximation in `W` leaves points `γ * (1, k)`; here `k` is integral on a cofinite `T`.
  refine (W.weak_approximation finite_empty).eq (fun ⟨γ, k, _⟩ ↦ ?_) hD.1
  -- Iwasawa: `(1, k) * κ = H.radicalElement c z * H.levi (t, x)` with `κ` in the maximal compact
  -- group.
  obtain ⟨κ, hκ, t, -, -, c, z, x, h_iw⟩ := H.iwasawa (1, k) (wt := 0)
  obtain ⟨T, hT, hk : ∀ w ∈ T, k.atPlace w ∈ localIntGL ..⟩ :=
    k.eventually_atPlace_mem_localIntGL.exists_mem
  -- This element has the components of `κ` on `Tᶜ.conjClosure` and those of `k⁻¹` elsewhere.
  have h_int : k⁻¹ * componentOn n Tᶜ (k * κ.2) ∈ stdLevel E n := by
    simp +contextual [mem_stdLevel_iff, ite_mem, mem_stdLevel_iff.1 hκ.2, hk]
  -- It is `a * b` with `a` supported on `S ∪ S̄` and `b` integral and trivial on `S`.
  obtain ⟨a, ha, b, hb, hab, h_ab⟩ :=
    exists_supportedOn_mul_trivialOn S (k⁻¹ * componentOn n Tᶜ (k * κ.2))
  calc D (γ.val * (1, k)) = D (1, k) := hD.2 _ γ.property _
    _ = D ((1, k) * (1, a) * (1, b)) := by rw [hK b ⟨(h_ab h_int).2, hb⟩, h_on a ha]
    _ = D (closurePart Tᶜ ((1, k) * κ)) := by simp [closurePart, mul_assoc, ← hab, Prod.map]
    _ = D (closurePart Tᶜ (H.levi (t, x))) := by
      rw [h_iw, map_mul, closurePart_radicalElement, h_rad]
    _ = D 1 := hD.apply_closurePart_levi_eq_apply_one H h_rad hF hT t x

end New.Exchange

end EqualRankConstant
