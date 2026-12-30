module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.RingTheory.PicardGroup
import TauCeti.NumberTheory.NumberField.CMField.SumTwoSquares
import TauCeti.RingTheory.Valuation.Pair.Star
public import Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Lib.ClassField.Places.Ideles
public import Lib.GaloisRep.BaseChange.Defs
import Lib.Adelic.Adeles.StrongApproximation
import Lib.Adelic.Unitary.GramMatrix
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.CMSplittingCharacters
import Lib.ClassField.Global.NormTheorems
import Lib.GaloisRep.Hilbert90.TameActions
import Lib.GaloisRep.Hilbert90.UnitaryGroups
import Lib.General.LinearAlgebra.MatrixPolynomials

/-!
# Sums of two squares, Landherr's theorem and the Hasse principle for unitary cocycles

Let `E` be a CM field with `HasEnoughRootsOfUnity E 5040`, and let `F` be its maximal real subfield.
The file starts with a result on sums of two squares in quadratic algebras over `F`. It then proves
Landherr's theorem: a hermitian space that has an orthonormal frame at the finite places is
determined up to rational isometry by its signs at the infinite places. Finally it proves the Hasse
principle for cocycles of a cyclic Galois group of prime order in the definite unitary group, which
is used for base change. There `E' / E` is a Galois extension of CM fields of prime degree, and
`σ ≠ 1` generates its group.

## Main definitions and results

* `New.exists_sq_add_sq_quadraticAlgebra`: for `E` with a CM type, a totally positive `p` in `F` is
  a sum of two squares in `F[X] / (X² - (q p - B²))` for every `B` in `F`. This holds when `p` has
  valuation `1` outside a set `S` of finite places of `E`, and `q` has valuation `1` at the places
  of `S` and at their complex conjugates.
* `New.Core.exists_form_eq_one`: a hermitian matrix representing `1` over the adeles does so over
  `E`.
* `New.Core.exists_rat_frame_of_adelic`: the same for a diagonal matrix of signs, by induction on
  the columns.
* `New.Space.landherr`, `New.Space.exists_x_eq_and_ratEmbed_conj_eq`: two spaces with the same signs
  differ by a rational change of basis and by moving the point.
* `New.U.hasse_principle_coboundary`: a cocycle that splits over the finite adeles splits
  rationally; the proof combines Hilbert 90 for `GL n` with Landherr's theorem `New.Space.landherr`.

Notions from other files:
* `New.CMType`: makes the field `E` a CM number field with a chosen complex embedding `Φ w` of `E`
  for each infinite place `w`.
* `New.𝔸`: the product of one copy of `ℂ` for each infinite place of `E` and the finite adeles
  `𝔸f E`; this is the adele ring of `E` when `E` is totally complex.
* `New.Space`: a hermitian space with a point. It is a matrix `J` over `E` and `x : GL n (𝔸 E)`
  with `xᴴ J x` equal to `New.stdForm E s`, which is `diag(s)` at the infinite places and `1` at
  the finite places.

## Relation to the literature

Known result: Landherr's Hasse principle for hermitian forms. The Hasse principle is proved only
for adelically unimodular spaces of equal signature over a CM field containing the roots of unity of
order 5040. It uses Hasse's norm theorem and strong approximation for the adeles instead of
Hasse-Minkowski. Source: W.
Landherr, Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper, Abh. Math.
Sem. Hamburg 11 (1936) 245-248; M. Kneser, Lectures on Galois cohomology of classical groups, TIFR
47 (1969), §5.5.

## References

* [Kneser, *Lectures on Galois Cohomology of Classical Groups*
  (§5.5, Landherr's theorem (Form I), pp. 76-77)][kneser1969]
-/

@[expose] public section

/-!
## A totally positive number as a sum of two squares

Here `QuadraticAlgebra F μ 0` is `F[X] / (X² - μ)`.
-/

section SumOfTwoSquares

open Algebra QuadraticAlgebra Set
open NumberField hiding IsTotallyPositive

/-- Let `E` be a CM field with a CM type and a primitive root of unity of order `5040`, and let `p`,
`q`, `B` lie in its maximal real subfield `F`. Suppose that `p` is totally positive and has
valuation `1` at every finite place of `E` outside `S`. Suppose also that `q` has valuation `1` at
every place of `S` and at its complex conjugate. Then `p` is a sum of two squares in
`F[X] / (X² - (q p - B²))`: it is the norm of an element of the extension of this algebra by a
square root of `-1`. -/
lemma New.exists_sq_add_sq_quadraticAlgebra {E : Type} [Field E] [CMType E]
    [HasEnoughRootsOfUnity E 5040]
    (p q B : maximalRealSubfield E) {S : Set (FinPlace E)} (hp_pos : IsTotallyPositive p)
    (hp_unit : ∀ w ∉ S, w.valuation E p = 1) (hq_unit : ∀ w ∈ S.conjClosure, w.valuation E q = 1) :
    ∃ z : QuadraticAlgebra (QuadraticAlgebra (maximalRealSubfield E) (q * p - B ^ 2) 0) (-1) 0,
      z.norm = ⟨p, 0⟩ := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 5040
  have h₄ : IsPrimitiveRoot (ζ ^ 1260) 4 := hζ.pow_of_dvd (p := 1260) (by decide) (by decide)
  have h₇ : IsPrimitiveRoot (ζ ^ 720) 7 := hζ.pow_of_dvd (p := 720) (by decide) (by decide)
  have hpq (v : FinPlace (maximalRealSubfield E)) :
      v.valuation (maximalRealSubfield E) p = 1 ∨ v.valuation (maximalRealSubfield E) q = 1 := by
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) v
    have h_iff (t : maximalRealSubfield E) :
        w.valuation E t = 1 ↔ v.valuation (maximalRealSubfield E) t = 1 := by
      have h := (isEquiv_comap_locMap (algebraMap (maximalRealSubfield E) E) hw).eq_one_iff_eq_one
        (x := algebraMap (maximalRealSubfield E) (LocField v) t)
      simpa [locMap_algebraMap, v_algebraMap_eq_valuation,
        algebraMap_ofSubsemiring_apply] using h
    by_cases h : w ∈ S
    · exact .inr ((h_iff q).mp (hq_unit w (.inl h)))
    · exact .inl ((h_iff p).mp (hp_unit w h))
  obtain ⟨a, b, c, d, h_sum, h_cross⟩ :=
    NumberField.IsCMField.exists_sq_add_sq_add_mul_eq_of_isPrimitiveRoot h₄ h₇ B
      (NumberField.isTotallyPositive_iff.mpr fun _ hw ↦
        hp_pos (InfinitePlace.embeddingOfIsReal hw)) hpq
  refine ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ?_⟩
  ext : 1
  · simp [norm_def]
    linear_combination h_sum
  · simp [norm_def]
    linear_combination 2 * h_cross

end SumOfTwoSquares

/-!
## Landherr's theorem

Vectors are one-column matrices `Matrix n Unit _`.
-/

namespace New

open Matrix Cohomology Complex Set Function
open NumberField hiding IsTotallyPositive

-- `s` gives the signs of a space at the infinite places.
variable {E : Type} {n : Type*} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Let `E` be a CM field and `x` a finite adele of `E`. Then there are finite adeles `a` and
`b = 1 + x a` of the same norm: `ā a = b̄ b`. -/
private lemma exists_finAdele_norm_eq_norm_one_add_mul (x : 𝔸f E) :
    ∃ a b : 𝔸f E, 1 + x * a = b ∧ star a * a = star b * b := by
  have h_two : IsUnit (2 : 𝔸f E) := by
    exact_mod_cast isUnit_natCast_finAdele (E := E) two_ne_zero
  exact (isValuationPair_iff.mp isValuationPair_Ô).exists_one_add_mul_eq_and_star_mul_self_eq
    h_two x

/-- Let `E` be a CM field and `σ` an adele of `E`, written as a `1 × 1` matrix. Then there are
adeles `a` and `b = 1 + σ a` of the same norm: `ā a = b̄ b`. -/
lemma Core.exists_norm_eq_norm_one_add_mul (σ : Matrix Unit Unit (𝔸 E)) :
    ∃ a b : Matrix Unit Unit (𝔸 E), 1 + σ * a = b ∧ aᴴ * a = bᴴ * b := by
  -- At a complex place take `a = b = (1 - x)⁻¹`, or `a = -1/2`, `b = 1/2` if `x = 1`.
  have h_inf (x : ℂ) : ∃ a b : ℂ, 1 + x * a = b ∧ star a * a = star b * b := by
    by_cases hx : x = 1
    · exact ⟨-2⁻¹, 2⁻¹, by norm_num [hx], by simp⟩
    · exact ⟨(1 - x)⁻¹, (1 - x)⁻¹, by field [sub_ne_zero.2 (Ne.symm hx)], rfl⟩
  have h_fin (x : 𝔸f E) : ∃ a b : 𝔸f E, 1 + x * a = b ∧ star a * a = star b * b :=
    exists_finAdele_norm_eq_norm_one_add_mul x
  choose a b hab using h_inf
  obtain ⟨a', b', h_shear, h_norm⟩ := h_fin (σ () ()).2
  refine ⟨of fun _ _ ↦ (fun w ↦ a ((σ () ()).1 w), a'),
    of fun _ _ ↦ (fun w ↦ b ((σ () ()).1 w), b'), ?_, ?_⟩
  · simp [← ext_iff, Matrix.mul_apply, Prod.ext_iff, hab, h_shear, funext_iff]
  · simpa [← ext_iff, Matrix.mul_apply, Prod.ext_iff, h_norm, funext_iff] using fun w ↦ (hab _).2

omit [DecidableEq n] in
/-- Let `K` be a matrix over `E` that represents `1` over the adeles, into which `toAdele` embeds
`E`, and let `S` be finite. Then the value of `K` at some rational vector has positive real part
under each embedding `Φ w` of the CM type and is a unit at `S.conjClosure`, the places of `S` and
their conjugates. -/
lemma Core.exists_form_pos_and_unit {K : Matrix n n E} (z : Matrix n Unit (𝔸 E))
    (hz : zᴴ * K.map toAdele * z = 1) {S : Set (FinPlace E)} (hS : S.Finite) :
    ∃ u : Matrix n Unit E,
      (∀ w : InfinitePlace E, 0 < (Φ w ((uᴴ * (K * u)) () ())).re) ∧
      ∀ w ∈ S.conjClosure, w.valuation E ((uᴴ * (K * u)) () ()) = 1 := by
  classical
  -- Both conditions define an open set `U` of adeles that contains `1`.
  let U : Set (𝔸 E) := (univ.pi fun _ : InfinitePlace E ↦ {c : ℂ | 0 < c.re}) ×ˢ
    ⋂ w ∈ S.conjClosure, evalAt w ⁻¹' {x : LocField w | Valued.v.restrict x = 1}
  have hU_open : IsOpen U :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_re_gt 0).prod <|
      hS.conjClosure.isOpen_biInter fun w _ ↦
      (Valued.isOpen_sphere _ one_ne_zero).preimage (continuous_evalAt w)
  -- Strong approximation: approximate `z` by a rational `u` plus a term supported off `S` and
  -- its conjugate.
  obtain ⟨⟨u, y⟩, h_mem⟩ :=
    (Exchange.denseRange_rat_matrix_add hS.conjClosure.infinite_compl.nonempty 1).exists_mem_open
      (hU_open.preimage (f := fun x : Matrix n Unit (𝔸 E) ↦ (xᴴ * K.map toAdele * x) () ())
        (by fun_prop)) ⟨z, by simp [U, hz]⟩
  refine ⟨u, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · -- At the infinite places the second term is `0`.
    simpa [U, ← Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] using
      h_mem.1 w (mem_univ w)
  · -- It is `0` at `w` and at its conjugate as well.
    have hw_conj : star w ∈ S.conjClosure := by simpa [conjClosure, or_comm] using hw
    simpa [U, hw, hw_conj, idem_apply, -compl_sup, -mem_union, ← Matrix.map_mul,
      Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] using mem_iInter₂.1 h_mem.2 w hw

omit [DecidableEq n] in
/-- The scalar `(xᴴ * (K * y)) () ()` of a matrix `K` evaluated on column vectors `x` and `y`. -/
private abbrev Core.hermEntry {R : Type*} [CommRing R] [StarRing R] (K : Matrix n n R)
    (x y : Matrix n Unit R) : R :=
  (xᴴ * (K * y)) () ()

omit [DecidableEq n] in
/-- Expanding `Core.hermEntry K` on a linear combination `a • u + b • v`. -/
private lemma Core.hermEntry_smul_add_smul {R : Type*} [CommRing R] [StarRing R]
    (K : Matrix n n R)
    (u v : Matrix n Unit R) (a b : R) :
    Core.hermEntry K (a • u + b • v) (a • u + b • v) =
      star a * a * Core.hermEntry K u u + star a * b * Core.hermEntry K u v +
        star b * a * Core.hermEntry K v u + star b * b * Core.hermEntry K v v := by
  simp [Core.hermEntry, Matrix.add_mul, Matrix.mul_add]
  ring

/-- Given elements `p, q, r, s` fixed by `star` with `p * r + q * s = 0` and an element `i` with
`i * i = -1` and `star i = -i`, the elements `α = p + q * i` and `β = r * i - s` satisfy
`star α * α = p * p + q * q`, `star β * β = r * r + s * s`, and `star β * α = star α * β`. -/
private lemma Core.exists_pair_norm_eq_sum_sq {R : Type*} [CommRing R] [StarRing R]
    {i p q r s : R} (hi_sq : i * i = -1) (hi_star : star i = -i)
    (hp : star p = p) (hq : star q = q) (hr : star r = r) (hs : star s = s)
    (h_im : p * r + q * s = 0) :
    ∃ α β : R, star α * α = p * p + q * q ∧ star β * β = r * r + s * s ∧
      star β * α = star α * β := by
  refine ⟨p + q * i, r * i - s, ?_⟩
  simp only [star_add, star_sub, star_mul', hp, hq, hr, hs, hi_star]
  exact ⟨by linear_combination -(q * q) * hi_sq, by linear_combination -(r * r) * hi_sq,
    by linear_combination -(2 * i) * h_im⟩

omit [DecidableEq n] in
/-- Hasse principle for representing `1`: let `E` satisfy `HasEnoughRootsOfUnity E 5040` and let `K`
be a hermitian matrix over `E`, possibly degenerate. If `zᴴ K z = 1` for an adelic vector `z`, then
`wᴴ K w = 1` for a vector `w` over `E`. -/
lemma Core.exists_form_eq_one [HasEnoughRootsOfUnity E 5040]
    (K : Matrix n n E) (hK : Kᴴ = K) (z : Matrix n Unit (𝔸 E))
    (hz : zᴴ * K.map toAdele * z = 1) : ∃ w : Matrix n Unit E, wᴴ * K * w = 1 := by
  let N (u : Matrix n Unit E) : maximalRealSubfield E :=
    ⟨Core.hermEntry K u u, mem_maximalRealSubfield_iff_star_eq.2
      (IsHermitian.star_dotProduct_mulVec_comm hK _ _)⟩
  -- First `u` with `N u` positive at infinity, then `v` with `N v` a unit at the finitely many
  -- places where `N u` is not, and at their conjugates.
  obtain ⟨u, hu_pos, -⟩ := exists_form_pos_and_unit z hz finite_empty
  have hu : (N u : E) ≠ 0 := fun h_zero ↦ by
    simpa [show (uᴴ * (K * u)) () () = 0 from h_zero] using hu_pos Classical.ofNonempty
  let S : Set (FinPlace E) := {w | w.valuation E (N u : E) ≠ 1}
  have hS : S.Finite := by simpa [S] using finite_setOf_valued_val_ne_one
                             (principalIdele (.mk0 _ hu))
  obtain ⟨v, -, hv_unit⟩ := exists_form_pos_and_unit z hz hS
  -- Each real embedding of `E⁺` is the restriction of some `Φ w`.
  have h_tot : IsTotallyPositive (N u) := fun φ ↦ by
    obtain ⟨w, hw⟩ := bijective_cmType_restrict.surjective (ofRealHom.comp φ)
    exact (hu_pos w).trans_eq (congrArg re (RingHom.congr_fun hw (N u)))
  -- With `2 B = uᴴ K v + vᴴ K u` and `μ = N v * N u - B²`, write `N u` as a sum of the two squares
  -- `(p + r √μ)²` and `(q + s √μ)²`.
  let B : maximalRealSubfield E := (N (u + v) - N u - N v) / (1 + 1)
  let μ : maximalRealSubfield E := N v * N u - B ^ 2
  obtain ⟨p, q, r, s, h_re, h_im⟩ : ∃ p q r s : maximalRealSubfield E,
      p * p + q * q + μ * (r * r + s * s) = N u ∧ p * r + q * s = 0 := by
    obtain ⟨⟨x, y⟩, hxy⟩ :=
      exists_sq_add_sq_quadraticAlgebra (N u) (N v) B h_tot (fun _ ↦ not_not.1) hv_unit
    obtain ⟨h_re, h_im⟩ : x.re * x.re + μ * x.im * x.im + (y.re * y.re + μ * y.im * y.im) = N u ∧
        x.re * x.im + x.im * x.re + (y.re * y.im + y.im * y.re) = 0 := by
      simpa [QuadraticAlgebra.norm_def, QuadraticAlgebra.ext_iff] using hxy
    exact ⟨x.re, y.re, x.im, y.im, by linear_combination h_re, by linear_combination h_im / 2⟩
  obtain ⟨i, hi_sq, hi_star⟩ := HasEnoughRootsOfUnity.exists_mul_self_eq_neg_one (E := E)
  -- Let `α = p + i q` and `β = i (r + i s)`. The vector `(α / N u) u + β (v - (B / N u) u)` has
  -- norm `(ᾱ α + μ β̄ β) / N u = 1`. The cross terms cancel because `ᾱ β` is real (as
  -- `p r + q s = 0`) and `uᴴ K (v - (B / N u) u)` is skew.
  let form (x y : Matrix n Unit E) : E := Core.hermEntry K x y
  have h_expand (a b : E) : form (a • u + b • v) (a • u + b • v) =
      star a * a * N u + star a * b * form u v + star b * a * form v u + star b * b * N v :=
    Core.hermEntry_smul_add_smul K u v a b
  have hB : form u v + form v u = 2 * B := by
    simp [form, Core.hermEntry, B, N, Matrix.add_mul, Matrix.mul_add]
    ring
  have hI_sq : (i : E) * i = -1 := by simpa using congrArg (algebraMap (𝓞 E) E) hi_sq
  have hI_star : star (i : E) = -i := congrArg (algebraMap (𝓞 E) E) hi_star
  have h_real (x : maximalRealSubfield E) : star (x : E) = x :=
    mem_maximalRealSubfield_iff_star_eq.1 x.property
  have h_re_coe : (p * p + q * q + (N v * N u - B ^ 2) * (r * r + s * s) : E) = N u :=
    congrArg Subtype.val h_re
  have h_im_coe : (p * r + q * s : E) = 0 := congrArg Subtype.val h_im
  obtain ⟨α, β, hα, hβ, h_cross⟩ : ∃ α β : E, star α * α = p * p + q * q ∧
      star β * β = r * r + s * s ∧ star β * α = star α * β :=
    Core.exists_pair_norm_eq_sum_sq hI_sq hI_star (h_real p) (h_real q) (h_real r) (h_real s)
      h_im_coe
  let w : Matrix n Unit E := ((α - β * B) / N u) • u + β • v
  have h_norm : form w w = 1 := by
    simp only [w, h_expand, star_div₀, star_sub, star_mul', h_real]
    field_simp
    linear_combination h_re_coe + hα + (N v * N u - B ^ 2 : E) * hβ
      + (star α * β - star β * β * B) * hB + (form v u - B) * h_cross
  exact ⟨w, ext fun _ _ ↦ by simpa only [form, Matrix.mul_assoc, Matrix.one_apply_eq] using h_norm⟩

/-- If `uᴴ u = 1`, and `u` and `uᴴ` are eigenvectors of `D` with eigenvalue `c`, then shearing by
`1 + u ρ` adds `c (u ρ + (u ρ)ᴴ + ρᴴ ρ)` to `D`. -/
private lemma Core.conjTranspose_one_add_mul_mul_self {R : Type*} [CommRing R] [StarRing R] {c : R}
    {D : Matrix n n R} {u : Matrix n Unit R} (hu : uᴴ * u = 1) (h_column : D * u = c • u)
    (h_row : uᴴ * D = c • uᴴ) (ρ : Matrix Unit n R) :
    (1 + u * ρ)ᴴ * D * (1 + u * ρ) = D + c • (u * ρ + (u * ρ)ᴴ + ρᴴ * ρ) := by
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D u,
    ← Matrix.mul_assoc uᴴ u, h_column, h_row, hu]
  abel

/-- Let `J` be hermitian, `c * c = 1`, `wᴴ (c J) w = 1`, and let `J'` be `J` projected to the
orthogonal complement of `w`. For a matrix `A` there is `A'`, namely `A` with its columns projected
to that complement and `w` added to column `j`, with `A'ᴴ J A' = Aᴴ J' A + c eⱼ eⱼᵀ`. -/
private lemma Core.exists_gram_eq_gram_compl_add_single {J : Matrix n n E} (hJ : Jᴴ = J) {c : E}
    (hc : c * c = 1) {w : Matrix n Unit E} (hw : wᴴ * (c • J) * w = 1)
    (A : Matrix n n E) (j : n) :
    ∃ A' : Matrix n n E,
      A'ᴴ * J * A' = Aᴴ * (J - c • J * w * wᴴ * J) * A + Matrix.single j j c := by
  have hc_star : star c = c := by
    rcases mul_self_eq_one_iff.mp hc with rfl | rfl <;> simp
  let J' : Matrix n n E := J - c • J * w * wᴴ * J
  let β : Matrix Unit n E := -c • wᴴ * J * A + Matrix.single () j 1
  have hw_norm : wᴴ * J * w = c • 1 := by simp [← hw, smul_smul, hc]
  have hJ'_w : J' * w = 0 := by
    simp [J', Matrix.sub_mul, Matrix.mul_assoc, hw_norm, smul_smul, hc]
  have hw_J' : wᴴ * J' = 0 := by
    simp [J', Matrix.mul_sub, ← Matrix.mul_assoc, hw_norm, smul_smul, hc]
  have h_pair : wᴴ * J * (A + w * β) = c • Matrix.single () j 1 := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, hw_norm, β, smul_smul, hc]
  use A + w * β
  calc _ = (A + w * β)ᴴ * J' * (A + w * β) +
          c • ((wᴴ * J * (A + w * β))ᴴ * (wᴴ * J * (A + w * β))) := by
        simp [J', hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Aᴴ * J' * A + Matrix.single j j c := by
        simp [h_pair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hJ'_w, hw_J', hc, hc_star,
          ← Matrix.mul_assoc J' w]

variable [HasEnoughRootsOfUnity E 5040]

/-- Let `J` be hermitian over `E` and let `Xᴴ J X` be the diagonal matrix with the signs `s i` at
`i ∈ insert j t`, for an adelic matrix `X` and `j ∉ t`. Then some rational vector `w` has norm
`s j` for `J`, and some adelic matrix `X'` has Gram matrix the diagonal of the signs at `i ∈ t` for
`J` projected to the orthogonal complement of `w`. -/
private lemma Core.exists_adelic_frame_compl {j : n} {t : Finset n} (hj : j ∉ t)
    {J : Matrix n n E} {X : Matrix n n (𝔸 E)} (hJ : Jᴴ = J)
    (hX : Xᴴ * J.map toAdele * X = ∑ i ∈ insert j t, Matrix.single i i (s i : 𝔸 E)) :
    ∃ w : Matrix n Unit E, wᴴ * ((s j : E) • J) * w = 1 ∧ ∃ X' : Matrix n n (𝔸 E),
      X'ᴴ * (J - (s j : E) • J * w * wᴴ * J).map toAdele * X' =
        ∑ i ∈ t, Matrix.single i i (s i : 𝔸 E) := by
  -- `X * u`, column `j` of `X` times the sign `c`, has norm `1` for `c • J`; so has some
  -- rational `w`.
  let c : E := s j
  let u : Matrix n Unit (𝔸 E) := Matrix.single j () (toAdele c)
  set D : Matrix n n (𝔸 E) := ∑ i ∈ insert j t, Matrix.single i i (s i : 𝔸 E)
  have h_column : D * u = toAdele c • u := by
    simp +contextual [D, Matrix.sum_mul, Finset.sum_eq_single j, u, c]
  have hu : uᴴ * u = 1 := by simp [u, c, ← ext_iff, ← Int.cast_mul]
  have h_Xu_norm : (X * u)ᴴ * (c • J).map toAdele * (X * u) = 1 :=
    calc _ = toAdele c • (uᴴ * (Xᴴ * J.map toAdele * X * u)) := by
          simp [map_smul', Matrix.mul_assoc]
      _ = 1 := by simp [hX, h_column, hu, smul_smul, c, ← Int.cast_mul]
  obtain ⟨w, hw⟩ : ∃ w : Matrix n Unit E, wᴴ * (c • J) * w = 1 :=
    exists_form_eq_one (c • J) (by simp [c, hJ]) (X * u) h_Xu_norm
  -- Shear `X` to `X'`: column `j` becomes `0`, and `a * r i` times `X * u` is added to column
  -- `i ≠ j`. Here `r i` is the product of `w` with that column, and `a` has the same norm as
  -- `b = 1 + wᴴ J X u a`.
  let v : Matrix Unit n (𝔸 E) := (wᴴ * J).map toAdele
  let r : Matrix Unit n (𝔸 E) := v * X * (1 + -u * uᴴ)
  obtain ⟨a, b, hb, h_norm⟩ := exists_norm_eq_norm_one_add_mul (v * X * u)
  let ρ : Matrix Unit n (𝔸 E) := a * r + -uᴴ
  let X' : Matrix n n (𝔸 E) := X + X * u * ρ
  have h_pair : v * X' = b * r := by
    simp [← hb, X', ρ, r, Matrix.mul_add, Matrix.mul_assoc, Matrix.add_mul]
    abel
  have h_row : uᴴ * D = toAdele c • uᴴ := by
    simpa [D, conjTranspose_sum, c] using congrArg Matrix.conjTranspose h_column
  have hD : D = (∑ i ∈ t, Matrix.single i i (s i : 𝔸 E)) + toAdele c • (u * uᴴ) := by
    simp [D, u, c, hj, add_comm, ← Int.cast_mul]
  have h_shear : X'ᴴ * J.map toAdele * X' =
      (∑ i ∈ t, Matrix.single i i (s i : 𝔸 E)) + toAdele c • (rᴴ * (aᴴ * a) * r) :=
    calc _ = (1 + u * ρ)ᴴ * D * (1 + u * ρ) := by
          simp [← hX, X', Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = D + toAdele c • (u * ρ + (u * ρ)ᴴ + ρᴴ * ρ) :=
          conjTranspose_one_add_mul_mul_self hu h_column h_row ρ
      _ = _ := by
          simp [hD, ρ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          abel
  -- Let `J'` be `J` projected to the orthogonal complement of `w`. The shear adds `c rᴴ aᴴ a r`
  -- to the Gram matrix for `t`, and the projection subtracts `c rᴴ bᴴ b r`, which is the same.
  let J' : Matrix n n E := J - c • J * w * wᴴ * J
  have h_frame : X'ᴴ * J'.map toAdele * X' = ∑ i ∈ t, Matrix.single i i (s i : 𝔸 E) :=
    calc _ = X'ᴴ * J.map toAdele * X' - toAdele c • ((v * X')ᴴ * (v * X')) := by
          simp [J', v, hJ, Matrix.map_sub, map_smul', Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc]
      _ = _ := by simp [h_shear, h_pair, h_norm, Matrix.mul_assoc]
  exact ⟨w, hw, X', h_frame⟩

/-- Hasse principle for partial frames: let `E` satisfy `HasEnoughRootsOfUnity E 5040`, let `J` be
hermitian over `E`, possibly degenerate, let `s` be a family of signs indexed by `n`, and let `D` be
the diagonal matrix with the sign `s i` at `i ∈ t` and `0` elsewhere. If `Xᴴ J X = D` for a square
matrix `X` over the adeles `𝔸 E`, into which `toAdele` embeds `E`, then `Aᴴ J A = D` for a square
matrix `A` over `E`. -/
lemma Core.exists_rat_frame_of_adelic (t : Finset n) {J : Matrix n n E} {X : Matrix n n (𝔸 E)}
    (hJ : Jᴴ = J) (hX : Xᴴ * J.map toAdele * X = ∑ i ∈ t, Matrix.single i i (s i : 𝔸 E)) :
    ∃ A : Matrix n n E, Aᴴ * J * A = ∑ i ∈ t, Matrix.single i i (s i : E) := by
  -- Induction on `t`: split off a rational vector `w` of norm `s j` and pass to its complement.
  induction t using Finset.induction generalizing J X with
  | empty => exact ⟨0, by simp⟩
  | insert j t hj ih =>
    -- Split off a rational vector `w` of norm `s j`; a shear of `X` is then a frame for `J`
    -- projected to the orthogonal complement of `w`.
    obtain ⟨w, hw, X', h_frame⟩ := exists_adelic_frame_compl hj hJ hX
    obtain ⟨A, hA⟩ := ih (by simp [hJ, Matrix.mul_assoc]) h_frame
    -- Project the columns of `A` to the orthogonal complement of `w` and add `w` to column `j`.
    rw [Finset.sum_insert hj, add_comm, ← hA]
    exact exists_gram_eq_gram_compl_add_single hJ (by simp [← Int.cast_mul]) hw A j

/-- A case of Landherr's theorem. Let `E` be a CM field containing a primitive root of unity of
order `5040`, and let a `Space E n s` be a Hermitian matrix `J` over `E` together with an adelic
`x : GL n (𝔸 E)` such that `xᴴ J x` is `diag(s)` at the infinite places and `1` at the finite
places. Then any two such spaces `V`, `W` with the same signs `s` are equivalent over `E`: there is
`a : GL n E` with `aᴴ V.J a = W.J`.

This is a special case of [Kneser, *Lectures on Galois Cohomology of Classical Groups*
(§5.5, Landherr's theorem (2nd formulation), p. 77)][kneser1969]. -/
lemma Space.landherr (V W : Space E n s) : ∃ a : GL n E, a.valᴴ * V.J * a = W.J := by
  -- The matrix of a space with signs `s` is adelically, so rationally, equivalent to `diag(s)`.
  have h_diag (Y : Space E n s) : ∃ a : GL n E, a.valᴴ * Y.J * a = (signedSpace E s).J := by
    let X : GL n (𝔸 E) := Y.x * (signedSpace E s).x⁻¹
    have h_adelic : X.valᴴ * Y.J.map toAdele * X.val = (signedSpace E s).J.map toAdele :=
      gram_mul_of_gram_eq Y.gram_point (gram_inv_of_gram_eq (signedSpace E s).gram_point)
    obtain ⟨A, hA⟩ : ∃ A : Matrix n n E, Aᴴ * Y.J * A = (signedSpace E s).J := by
      simpa [signedSpace, sum_single_eq_diagonal] using Core.exists_rat_frame_of_adelic (s := s)
        Finset.univ Y.isHermitian_J (h_adelic.trans (by simp [signedSpace, sum_single_eq_diagonal]))
    exact ⟨(isUnit_of_mul_isUnit_right (x := Aᴴ * Y.J)
      (by simp [hA, signedSpace, Pi.isUnit_iff])).unit, hA⟩
  obtain ⟨a, ha⟩ := h_diag V
  obtain ⟨b, hb⟩ := h_diag W
  exact ⟨a * b⁻¹, gram_mul_of_gram_eq ha (gram_inv_of_gram_eq hb)⟩

/-- Landherr's theorem for spaces with a point, for a CM field `E` satisfying
`HasEnoughRootsOfUnity E 5040`. A space `Space E n s` is a Hermitian matrix `J` over `E` with a
point `x : GL n (𝔸 E)` such that `xᴴ J x` is `diag(s)` at the infinite places and `1` at the finite
places. Two spaces `V`, `W` with the same signs `s` differ by a rational change of basis `a` and by
moving the point by some `g` in the adelic unitary group `G E s`: `aᴴ V.J a = W.J`,
`W.x = a⁻¹ V.x g`, and under the embeddings `New.Space.ratEmbed` into `G E s` (sending `γ` to
`x⁻¹ γ x`), the map `γ ↦ a γ a⁻¹` from `U W.J` to `U V.J` becomes conjugation by `g`. Here
`g.toUnitary` is `g` as a matrix over `𝔸 E`, and `toAdele` embeds `E` in `𝔸 E`. -/
lemma Space.exists_x_eq_and_ratEmbed_conj_eq (V W : Space E n s) :
    ∃ (a : GL n E) (g : G E s) (h : a.valᴴ * V.J * a = W.J),
      W.x = (a.map toAdele)⁻¹ * V.x * g.toUnitary ∧
      ∀ γ : U W.J, V.ratEmbed (U.conj a h γ) = g * W.ratEmbed γ * g⁻¹ := by
  obtain ⟨a, ha⟩ := V.landherr W
  -- `a * W.x` is a second frame of `V.J`, so `V.x⁻¹ * a * W.x` preserves the standard form.
  have h_unitary : V.x⁻¹ * (a.map toAdele * W.x) ∈ U (stdForm E s) :=
    mem_unitaryGroupOf_iff.2 <| gram_mul_of_gram_eq (gram_inv_of_gram_eq V.gram_point)
      (gram_mul_of_gram_eq (by simp [← ha, Matrix.mul_assoc]) W.gram_point)
  refine ⟨a, G.toUnitary.symm ⟨_, h_unitary⟩, ha, by simp [mul_assoc], fun γ ↦ ?_⟩
  simp [ratEmbed, toRatCoords, U.map, MulEquiv.symm_apply_eq, mul_assoc, Subtype.ext_iff]

end New

/-!
## Galois descent and the Hasse principle for unitary cocycles

`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ`; `New.U.mapEnd` and `New.galoisGf`
are the entrywise actions of `σ` on rational and finite adelic unitary matrices.
-/

section UnitaryHassePrinciple

open NumberField Matrix Polynomial UniqueFactorizationMonoid ComplexOrder ComplexEmbedding
  Module Function IsGalois

namespace New

variable {E E' n : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E'] [IsGalois E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)}

open scoped Classical in
/-- A normal matrix over a CM field (one commuting with its conjugate transpose) is killed by
the radical of its characteristic polynomial. -/
@[simp]
lemma aeval_radical_charpoly [IsCMField E] {M : Matrix n n E} [IsStarNormal M] :
    aeval M (radical M.charpoly) = 0 := by
  -- The value `N` of the radical at `M` is nilpotent (Cayley–Hamilton) and commutes with `Nᴴ`, so
  -- the trace of `Nᴴ * N` is nilpotent, hence zero; under a complex embedding it is the sum of the
  -- squared norms of the entries of `N`.
  set N : Matrix n n E := aeval M (radical M.charpoly)
  obtain ⟨k, hk⟩ := exists_dvd_radical_self_pow M.charpoly_monic.ne_zero
  have h_nil : IsNilpotent N := ⟨k, by simpa [aeval_self_charpoly] using map_dvd (aeval M) hk⟩
  have h_trace : (Nᴴ * N).trace = 0 := (isNilpotent_trace_of_isNilpotent
    ((commute_conjTranspose_aeval M).isNilpotent_mul_left h_nil)).eq_zero
  simpa [AddMonoidHom.map_trace, conjTranspose_map _ (map_star_complex _), ← ext_iff,
    trace_conjTranspose_mul_self_eq_zero_iff] using congrArg (Φ Classical.ofNonempty) h_trace

/-- For E'/E a Galois extension of number fields of prime degree and σ ≠ 1 in its Galois group,
every element of E' fixed by σ lies in E. -/
lemma mem_range_algebraMap_of_fixed_of_prime (hσ : σ ≠ 1) [Fact (finrank E E').Prime] ⦃x : E'⦄
    (hx : σ x = x) :
    x ∈ (algebraMap E E').range := by
  -- The group has prime order, so every element is a power of `σ`.
  rw [RingHom.mem_range, ← Set.mem_range, mem_range_algebraMap_iff_fixed,
    (bijective_pow_of_ne_one_of_prime_finrank hσ).surjective.forall]
  simp [iterate_fixed hx]

/-- For E'/E a Galois extension of number fields of prime degree and σ ≠ 1 in its Galois group,
every finite adele of E' fixed by σ comes from a finite adele of E. Here `adeleMap σ` is the action
of σ on the finite adeles `𝔸f E'` and `finAdeleIncl E E'` includes the finite adeles of E in
these. -/
lemma mem_range_finAdeleIncl_of_adeleMap_eq (hσ : σ ≠ 1) [Fact (finrank E E').Prime] ⦃x : 𝔸f E'⦄
    (hx : adeleMap σ x = x) : x ∈ (finAdeleIncl E E').range := by
  rw [mem_range_finAdeleIncl_iff, (bijective_pow_of_ne_one_of_prime_finrank hσ).surjective.forall]
  have h_pow (i : ℕ) : adeleMap σ.toRingEquiv.toRingHom ^ i =
      adeleMap (σ ^ i).toRingEquiv.toRingHom :=
    adeleMap_gal_pow i
  simp only [AlgEquiv.toRingHom_toAlgHom] at hx
  simp [← h_pow, iterate_fixed hx]

/-- Hasse principle for `H¹(⟨σ⟩, U(n))`, with `U(n) = {g | gᴴ g = 1}`, where `E' / E` is a Galois
extension of CM fields of prime degree `p` and `σ ≠ 1` is in its Galois group. Let `s` be a point
over `E'` such that `s = u σ(u)⁻¹` for a point `u` over the finite adeles of `E'` and the twisted
norm `s σ(s) ⋯ σ^(p-1)(s)` is `1`. Then `s = g σ(g)⁻¹` for a point `g` over `E'`, written as
`σ(g) = s⁻¹ g`. Here `Gf E' n` is the unitary group over the finite adeles, `map` takes `s` into it,
and `U.mapEnd` and `galoisGf` apply `σ` to each entry, `map_star_CM` saying that `σ` commutes with
complex conjugation. Landherr's theorem needs that `E` has a CM type and a primitive root of unity
of order `5040` (`CMType`, `HasEnoughRootsOfUnity E 5040`). -/
lemma U.hasse_principle_coboundary [IsCMField E']
    {E : Type} [Field E] [CMType E] [Algebra E E'] [IsGalois E E']
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) [Fact (finrank E E').Prime]
    [HasEnoughRootsOfUnity E 5040] {s : U (1 : Matrix n n E')} (u : Gf E' n)
    (hs : map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
      (one_map_ringHom (algebraMap E' (𝔸f E'))) s = u * (galoisGf σ u)⁻¹)
    (hs_norm : twistedNorm (mapEnd (map_star_CM σ)) (finrank E E') s = 1) :
    ∃ g : U (1 : Matrix n n E'), mapEnd (map_star_CM σ) g = s⁻¹ * g := by
  -- Hilbert 90 for `GL n` gives `s = g σ(g)⁻¹`. The form `gᴴ g` descends to a matrix `J` over `E`
  -- that is everywhere locally isometric to the standard form, hence globally (Landherr):
  -- `lᴴ J l = 1`. Then `g l` is unitary and still splits `s`.
  let a : E' →+* 𝔸f E' := algebraMap E' (𝔸f E')
  have h_norm : twistedNorm (GeneralLinearGroup.map (σ : E' →+* E')) (orderOf σ) s.val = 1 := by
    rw [orderOf_eq_prime (p := finrank E E') (by simp [← card_aut_eq_finrank]) hσ,
      ← map_one (U (1 : Matrix n n E')).subtype, ← hs_norm]
    exact (map_twistedNorm (U (1 : Matrix n n E')).subtype (fun _ ↦ rfl) _ s).symm
  -- Hilbert 90 at level `1`, where the congruence condition always holds
  obtain ⟨g, -, hg : s.val.val * g.val.map (σ : E' →+* E') = g.val, -⟩ :=
    (σ.isTameAtLevel_orderOf (isOfFinOrder_of_finite σ)).hilbert90_gl (Y := s.val.val - 1)
      (.inl inferInstance) s.val (by simp) h_norm
  -- `u⁻¹ g` is fixed by `σ`, since `s` is split by both `u` and `g`; so it comes from `E`.
  have hs_mat : s.1.1.map a = (u * (galoisGf σ u)⁻¹).1.1 := congrArg (fun x : Gf E' n ↦ x.1.1) hs
  have h_fixed_adelic : (u.val⁻¹ * g.map a).map (adeleMap σ) = u.val⁻¹ * g.map a := by
    have hg_adelic : (u⁻¹).val.val * (s.val.val * g.val.map (σ : E' →+* E')).map a =
        (u⁻¹).val.val * g.val.map a := by rw [hg]
    -- `using!` identifies the inverse in `Gf E' n` with that in `GL n (𝔸f E')`.
    exact Units.ext <| by simpa [a, hs_mat, comp_def, mul_assoc] using! hg_adelic
  obtain ⟨y, hy⟩ : ∃ y : GL n (𝔸f E), y.map (adeleMap (algebraMap E E')) = u.val⁻¹ * g.map a :=
    exists_gl_map_eq_of_fixed (adeleMap_injective _) (mem_range_finAdeleIncl_of_adeleMap_eq hσ)
      h_fixed_adelic
  -- `gᴴ g` is fixed by `σ`, since `s` is unitary; so it comes from `E` too.
  have h_fixed_form : (star g * 1 * g).map (σ : E' →+* E') = star g * 1 * g := by
    refine Units.ext ?_
    simpa [star, conjTranspose_map (⇑σ) (map_star_CM (RingHom.ofClass σ)), ← inv_val_eq_conjTranspose,
      mul_assoc] using congrArg (fun M : Matrix n n E' ↦ Mᴴ * M) hg
  obtain ⟨J, hJ⟩ : ∃ J : GL n E, J.map (algebraMap E E') = star g * 1 * g :=
    exists_gl_map_eq_of_fixed (RingHom.injective _) (mem_range_algebraMap_of_fixed_of_prime hσ)
      h_fixed_form
  have hJ_mat : g.valᴴ * 1 * g.val = J.val.map (algebraMap E E') := congrArg Units.val hJ.symm
  -- Local isometries: `g` at the infinite places, `y` at the finite places.
  have h_infinite (w : InfinitePlace E) :
      (g.map (lift E' (Φ w))).valᴴ * signMatrix (1 : n → ℤˣ) * (g.map (lift E' (Φ w))).val =
        J.val.map (Φ w) := by
    simpa [← ext_iff, Matrix.mul_apply] using congrArg (Matrix.map · (lift E' (Φ w))) hJ_mat
  have h_adelic : (g.map a).valᴴ * 1 * (g.map a).val = J.val.map (a ∘ algebraMap E E') := by
    simpa [← ext_iff, Matrix.mul_apply, a] using congrArg (Matrix.map · a) hJ_mat
  have h_finite : y.valᴴ * 1 * y.val = J.val.map (algebraMap E (𝔸f E)) := by
    apply map_injective (adeleMap_injective (algebraMap E E'))
    -- `y` becomes `u⁻¹ g` over `E'`, and `u⁻¹` is unitary.
    simpa [← hy, comp_def, ↓map_conjTranspose_mul_mul, adeleMap_star] using!
      gram_mul_of_gram_eq (mem_unitaryGroupOf_iff.1 u⁻¹.property) h_adelic
  -- Landherr's theorem compares the space of `J` with the standard space `stdSpace E n`.
  let V : Space E n 1 := ⟨J, _, gram_mkAdelicGL (fun w ↦ gram_inv_of_gram_eq (h_infinite w))
    (gram_inv_of_gram_eq h_finite)⟩
  obtain ⟨l, hl : l.valᴴ * J.val * l.val = (stdSpace E n).J⟩ := V.landherr (stdSpace E n)
  refine ⟨⟨g * l.map (algebraMap E E'), mem_unitaryGroupOf_iff.2 (gram_mul_of_gram_eq hJ_mat ?_)⟩,
     eq_inv_mul_of_mul_eq ?_⟩
  · simp [← map_conjTranspose_mul_mul, map_star_CM, hl, stdSpace]
  · -- `σ` fixes `l`, so `s σ(g l) = s σ(g) l = g l`.
    ext
    simp only [AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom] at hg
    simp [U.map, ← mul_assoc, comp_def, hg]

end New

end UnitaryHassePrinciple
