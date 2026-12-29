module

public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Shimura.ThetaModuli.PELThetaTori
import Lib.Adelic.Adeles.StrongApproximation
import Lib.GaloisRep.Main.QuadraticStep
import Lib.Shimura.HeckeTower.Model
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic

/-!
# Existence of PEL data at levels good at all safe places, with the form ξ and a Lagrangian

PEL data (`New.PEL`) are the arithmetic input of the moduli problem; this file constructs them.

* `New.Variety.exists_lagrangian`: an isotropic set lies in a self-annihilating subgroup.
* `New.Variety.IsSafeGoodPEL`: PEL data of given rank, level and `β`, good at all safe places.
* `New.Variety.exists_pel`: PEL data of any nonzero rank at every nonzero level divisible by some
  `N` that lies in none of the places of a given finite set `B`, good at all safe places.

Conventions: `CMBase E` is a CM type `Φ` together with a base place `v₀`; `Φ v` is the embedding the
CM type picks at `v`, `ψf` the standard character of the finite adeles, `xiForm ξ x y = ξ yᴴ x`,
`Ô E` the integral finite adeles, and `torsionClass` the quotient map onto
`AdelicTorsion E (Fin n)`, whose kernel is the vectors with entries in `Ô E`.

Notions from other files:
* `HasEnoughRootsOfUnity E 5040`: `E` contains a primitive root of unity of order `7! = 5040`.
* `New.Variety.IsSafe 𝔑 w` (for `ℚ(√−d)` in `E`): the place u of ℚ(√−d) below w contains some
  (1 + √−d)/2 − b, b ∈ ℤ, that is coprime to its conjugate, and 𝔑 lies neither in w nor in any place
  above ū.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence` for sources.
-/

@[expose] public section

namespace New.Variety

open NumberField InfinitePlace FractionalIdeal Algebra Ideal Nat ThetaNull AddSubgroup QuadField
  Quotient

/-- Existence of Lagrangians. For an alternating bimultiplicative pairing `e` on an abelian
group, every isotropic set lies in a subgroup equal to its own annihilator. -/
lemma exists_lagrangian {V G : Type*} [AddCommGroup V] [CommGroup G] (e : V → V → G)
    (h_sub_div : ∀ x y z : V, e (x - y) z = e x z / e y z ∧ e z (x - y) = e z x / e z y)
    (h_alt : ∀ x : V, e x x = 1) (S : Set V) (hS : IsChain (fun x y : V ↦ e x y = 1) S) :
    ∃ Λ : AddSubgroup V, S ⊆ Λ ∧ ∀ x : V, x ∈ Λ ↔ ∀ y ∈ Λ, e x y = 1 := by
  -- Bundle the transpose so that the right annihilator is the stated left annihilator.
  let b : V →+ V →+ Additive G := AddMonoidHom.ofMapSub
    (fun x ↦ AddMonoidHom.ofMapSub (fun y ↦ Additive.ofMul (e y x)) (fun y z ↦ (h_sub_div y z x).1))
    (fun x y ↦ AddMonoidHom.ext fun z ↦ (h_sub_div x y z).2)
  have hb (x y : V) : b x y = 0 ↔ e y x = 1 := ofMul_eq_zero
  have diag (x : V) : b x x = 0 := (hb x x).2 (h_alt x)
  have swap (x y : V) (h : b x y = 0) : b y x = 0 := by
    simpa only [map_add, add_apply, diag, h, add_zero, zero_add] using diag (x + y)
  obtain ⟨Λ, hSΛ, hΛ⟩ := b.exists_subset_addSubgroup_mem_iff_forall_apply_eq_zero
    diag (s := S) fun x hx y hy ↦ by
      obtain rfl | hxy := eq_or_ne x y
      · exact diag x
      · exact (hS hx hy hxy).elim (fun h ↦ swap y x ((hb y x).2 h)) (hb x y).2
  exact ⟨Λ, hSΛ, fun x ↦ (hΛ x).trans <| forall₂_congr fun y _ ↦ hb y x⟩

open Filter Fin Finset in
/-- For every integer `c` of the CM field `E`, all large enough natural numbers `r` admit a padding
of `c` (`New.Variety.HasPadding E r c`). A padding is a choice of `r - 3` integers `aₗ` of `E` that
span `𝓞 E` over `ℤ` and satisfy `r = c̄ c + 3 + ∑ₗ āₗ aₗ` in `𝓞 E`, where the bar is complex
conjugation. -/
lemma eventually_hasPadding {E : Type} [Field E] [NumberField E] [IsCMField E] (c : 𝓞 E) :
    ∀ᶠ r : ℕ in atTop, HasPadding E r c := by
  -- Let `v` list `c` and a `ℤ`-basis `b` (of length `d`), and write `∑ (1 - v̄ v) = ∑ n i * b i`.
  -- This sum is real, so the norms of `c`, `c`, the `b i` and the `b i + n i` add up to the integer
  -- `2 * (1 + d) + ∑ n i ^ 2`. Pad with `∑ n i ^ 2 + 1` zeros and any number `m` of ones.
  let b : Module.Basis (Fin (Module.finrank ℤ (𝓞 E))) ℤ (𝓞 E) := Module.finBasis ℤ (𝓞 E)
  let d : ℕ := Module.finrank ℤ (𝓞 E)
  let v : Fin (1 + d) → 𝓞 E := append ![c] b
  obtain ⟨n, hn⟩ : ∃ a : Fin (Module.finrank ℤ (𝓞 E)) → ℤ, b.equivFun.symm a = ∑ l : Fin (1 + d),
    (1 - star (v l) * v l) := b.equivFun.symm.surjective (∑ l, (1 - star (v l) * v l))
  have hn_star : star (b.equivFun.symm n) = star (∑ l : Fin (1 + d), (1 - star (v l) * v l)) := by
    rw [hn]
  let zeros : ℕ := (∑ i, (n i * n i).natAbs) + 1
  -- A large `r` is `m + (1 + d + (d + zeros) + 3)` for some `m`.
  rw [← map_add_atTop_eq_nat (1 + d + (d + zeros) + 3), eventually_map]
  filter_upwards with m
  refine ⟨append (m := m) 1 (append v (append (n := zeros) (fun i ↦ b i + n i) 0)), ?_, ?_⟩
  · -- The list contains the basis `b`, so it spans.
    refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨natAdd _ (castAdd _ (natAdd _ i)), by simp [v]⟩
  change star c * c + 3 + ∑ l : Fin (m + (1 + d + (d + zeros))), _ = _
  rw [sum_univ_add]
  -- Expand the norms of `b i + n i`: the cross terms `∑ n i * b i` and `∑ n i * star (b i)` are
  -- given by `hn` and `hn_star`, and they cancel the norms of `c` and of the `b i`.
  -- After this unfolding, the goal is an identity in `∑ n i * b i` and its conjugate.
  simp only [Module.Basis.equivFun_symm_apply, zsmul_eq_mul, sum_univ_add, Fin.sum_univ_one,
    append_left, append_right, v, Matrix.cons_val_zero, sum_sub_distrib, Fin.sum_const,
    nsmul_eq_mul, mul_one, star_sum, star_mul, star_intCast, star_sub, star_add, star_one,
    star_natCast, star_star, Nat.cast_add, Nat.cast_one] at hn hn_star
  simp only [append_left, append_right, Pi.one_apply, star_one, mul_one, Fin.sum_const,
    nsmul_eq_mul, sum_univ_add, Pi.zero_apply, star_zero, mul_zero, sum_const_zero, add_zero, v,
    Fin.sum_univ_one, Matrix.cons_val_zero, star_add, star_intCast, mul_add, add_mul,
    sum_add_distrib, zeros, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
  have hsq : (∑ i : Fin d, (((n i * n i).natAbs : ℕ) : 𝓞 E)) =
      ∑ i : Fin d, (n i : 𝓞 E) * (n i : 𝓞 E) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg (n i)), Int.cast_mul]
  rw [hsq, hn, hn_star]
  ring

/-- For `s ≠ 0`, the inverse different of a number field `K` contains an `a` with `μ a ≡ 1` modulo
`s` for some `μ` in the different: `c s + μ a = 1` for an integer `c` of `K`. -/
lemma exists_mem_differentIdeal_mem_dual_smul_add_mul_eq_one {K : Type*} [Field K]
    [NumberField K] {s : ℕ} (hs : s ≠ 0) :
    ∃ c : 𝓞 K, ∃ μ ∈ differentIdeal ℤ (𝓞 K),
      ∃ a ∈ (dual ℤ ℚ 1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K),
        c • (s : K) + algebraMap (𝓞 K) K μ * a = 1 := by
  let codiffK : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := dual ℤ ℚ 1
  -- The ideal `(s)` and a principal multiple of the inverse different add up to `𝓞 K`.
  obtain ⟨μ₀, h_sum⟩ : ∃ μ₀ : K,
      coeIdeal (span {(s : 𝓞 K)}) + spanSingleton (nonZeroDivisors (𝓞 K)) μ₀ * codiffK = 1 :=
    IsDedekindDomain.exists_add_spanSingleton_mul_eq coeIdeal_le_one
      (by simpa [spanSingleton_eq_zero_iff]) (dual_ne_zero ℤ ℚ one_ne_zero)
  obtain ⟨c, a, ha, h_one⟩ : ∃ c : 𝓞 K, ∃ a ∈ codiffK, c • (s : K) + μ₀ * a = 1 := by
    simpa [mem_add, mem_singleton_mul, -Subtype.exists] using one_le.mp h_sum.ge
  -- `μ₀` times the inverse different lies in `𝓞 K`, so `μ₀` lies in the different.
  obtain ⟨μ, hμ, rfl⟩ : ∃ μ ∈ differentIdeal ℤ (𝓞 K), algebraMap (𝓞 K) K μ = μ₀ :=
    (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)).ge ((le_div_iff_mul_le (by simp [codiffK])).mpr
      (le_add_self.trans_eq h_sum) (mem_spanSingleton_self (nonZeroDivisors (𝓞 K)) μ₀))
  exact ⟨c, μ, hμ, a, ha, h_one⟩

/-- For any real numbers `t v`, some integer `z` of `E` has `t v < Im (Φ v z)` at every infinite
place `v`. -/
lemma exists_forall_lt_im_Φ {E : Type} [Field E] [CMBase E] (t : InfinitePlace E → ℝ) :
    ∃ z : 𝓞 E, ∀ v : InfinitePlace E, t v < (Φ v (z : E)).im := by
  -- By `exists_hasFundDomain_toAdele`, every point of `ℂ ^ f` (`f` the number of infinite places)
  -- is moved by an integer into a ball of fixed radius `C`. Move the point with imaginary parts
  -- `-(t v + C + 1)`.
  obtain ⟨C, -, -, D, hD, -, -, h_fund⟩ := exists_hasFundDomain_toAdele (E := E)
  obtain ⟨y, hy, -⟩ : ∃! y : E,
      toAdele.toAddMonoidHom y +
        (fun v : InfinitePlace E ↦ { re := 0, im := -(t v + C + 1) }, 0) ∈ D :=
    h_fund (fun v ↦ ⟨0, -(t v + C + 1)⟩, 0)
  -- the point `y` is integral, and its shifted embeddings lie in the ball of radius `C`
  obtain ⟨hy_ball, hy_int⟩ := hD hy
  have hy_adele : algebraMap E (𝔸f E) y ∈ Ô E := by simpa using hy_int
  refine ⟨⟨y, algebraMap_mem_Ô.mp hy_adele⟩, fun v ↦ ?_⟩
  have h_norm : ‖Φ v y + ⟨0, -(t v + C + 1)⟩‖ ≤ C :=
    (norm_le_pi_norm _ v).trans (mem_closedBall_zero_iff.mp hy_ball)
  have h_im := neg_le_of_abs_le ((Complex.abs_im_le_norm _).trans h_norm)
  simp only [Complex.add_im] at h_im
  change t v < (Φ v y).im
  linarith

/-- `ψf` is trivial on `x Ô` for every `x` in the inverse different of `E`. -/
lemma forall_ψf_mul_eq_one_of_mem_dual {E : Type} [Field E] [NumberField E] {x : E}
    (hx : x ∈ (dual ℤ ℚ 1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)) :
    ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) x) = 1 := by
  let codiffE : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := dual ℤ ℚ 1
  -- `ψf` is trivial on `x Ô` exactly when `x` times the different is integral.
  refine forall_ψf_mul_eq_one_iff.mpr fun e he ↦ ?_
  have he_inv : (e : E) ∈ codiffE⁻¹ := (coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)).le ⟨e, he, rfl⟩
  obtain ⟨w, -, hw⟩ : (e : E) * x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) :=
    (mem_inv_iff (by simp [codiffE])).mp he_inv _ hx
  have h_int : IsIntegral ℤ (e * x : E) := by
    rw [← hw]
    exact w.prop
  rwa [← algebraMap_mem_Ô, map_mul] at h_int

/-- Under `Φ v`, the imaginary part of `s (z - star z)` is `2 s` times that of `z`. -/
private lemma im_Φ_natCast_mul_sub_star {E : Type} [Field E] [CMBase E] (s : ℕ) (z : 𝓞 E)
    (v : InfinitePlace E) :
    (Φ v (↑(s * (z - star z)) : E)).im = 2 * (s : ℝ) * (Φ v (z : E)).im := by
  have h_im_star : (Φ v (star (z : E))).im = -(Φ v (z : E)).im := by
    rw [map_star_complex]
    rfl
  have hsz : ((s * (z - star z) : 𝓞 E) : E) = (s : E) * ((z : E) - star (z : E)) := rfl
  rw [hsz, map_mul, map_natCast, map_sub, ← Complex.ofReal_natCast, Complex.im_ofReal_mul,
    Complex.sub_im, h_im_star]
  ring

/-- For `a` in the maximal real subfield `E⁺`, purely imaginary `γ : 𝓞 E` (`star γ = -γ`), and
`z : 𝓞 E`, the sum `a * γ + s * (z - star z)` is purely imaginary. -/
private lemma star_mul_add_natCast_mul_sub_star {E : Type} [Field E] [CMBase E]
    (a : maximalRealSubfield E) {γ : 𝓞 E} (hγ_star : star γ = -γ) (s : ℕ) (z : 𝓞 E) :
    star ((a : E) * (γ : E) + ↑(s * (z - star z))) =
      -((a : E) * (γ : E) + ↑(s * (z - star z))) := by
  rw [star_add, star_mul', RingOfIntegers.coe_eq_algebraMap ((s : 𝓞 E) * (z - star z)), map_mul,
    map_natCast, map_sub, star_mul', star_natCast, star_sub,
    ← RingOfIntegers.coe_eq_algebraMap z, ← RingOfIntegers.coe_eq_algebraMap (star z),
    coe_star_ringOfIntegers, star_star, ← coe_star_ringOfIntegers, hγ_star,
    RingOfIntegers.coe_eq_algebraMap (-γ), map_neg, ← RingOfIntegers.coe_eq_algebraMap γ,
    mem_maximalRealSubfield_iff_star_eq.mp a.property]
  ring

/-- Multiplying `ξ = a γ + s (z - star z)` by `γ μ` gives `-1` modulo `s`: since `γ ^ 2 = -1` and
`c s + μ a = 1` in `E⁺`, the term `γ μ a γ` is `-μ a = c s - 1`, and the other term is a multiple
of `s`. -/
private lemma algebraMap_natCast_mul_sub_one_eq_smul {E : Type} [Field E] [CMBase E]
    {s : ℕ} {c μ : 𝓞 (maximalRealSubfield E)} {a : maximalRealSubfield E}
    (h_one : c • (s : maximalRealSubfield E) + algebraMap _ (maximalRealSubfield E) μ * a = 1)
    {γ : 𝓞 E} (hγ_sq : γ * γ = -1) (z : 𝓞 E) :
    algebraMap (𝓞 E) E (s * (μ • γ * (z - star z) + c • 1) - 1) =
      (γ * algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) μ) •
        ((a : E) * (γ : E) + ↑(s * (z - star z))) := by
  -- The terms in `z - star z` agree; what is left follows from `c s + μ a = 1` and `γ ^ 2 = -1`.
  have h_one_E : ((c • (s : maximalRealSubfield E) +
      algebraMap _ (maximalRealSubfield E) μ * a : maximalRealSubfield E) : E) = 1 := by
    rw [h_one, OneMemClass.coe_one]
  have hγ_sq_E : (γ : E) * γ = -1 := by simpa using congrArg (algebraMap (𝓞 E) E) hγ_sq
  linear_combination (norm := skip) h_one_E - ((μ • a : maximalRealSubfield E) : E) * hγ_sq_E
  have hF (x : 𝓞 (maximalRealSubfield E)) :
      algebraMap (𝓞 E) E (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) x) =
        ((algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) x :
          maximalRealSubfield E) : E) := rfl
  have hsF : ((s : maximalRealSubfield E) : E) = s := rfl
  simp only [smul_def, RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_natCast, map_add,
    map_one, Algebra.smul_def, hF, Subfield.coe_add, Subfield.coe_mul, hsF, sub_eq_zero]
  ring

/-- For `s ≠ 0` there is a purely imaginary `ξ` in the inverse different of `E`, with positive
imaginary parts under the CM type, that generates the inverse different at the primes of `s`. -/
lemma exists_star_eq_neg_and_im_pos {E : Type} [Field E] [CMBase E]
    [HasEnoughRootsOfUnity E 5040] {s : ℕ} (hs : s ≠ 0) :
    ∃ (ξ : E) (c : 𝓞 E),
      -- (a) `ξ` is purely imaginary, in the upper half plane under the CM type
      star ξ = -ξ ∧ (∀ v : InfinitePlace E, 0 < (Φ v ξ).im) ∧
      -- (b) `ξ` lies in the inverse different
      (∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) ∧
      -- (c) for some `m` in the different, `m ξ` is congruent to `-1` modulo `s`
      ∃ m ∈ differentIdeal ℤ (𝓞 E), algebraMap (𝓞 E) E (s * c - 1) = m • ξ := by
  -- With `F = E⁺` and `γ ^ 2 = -1`, take `ξ = a γ + s (z - star z)`, where `a` lies in the inverse
  -- different of `F` and generates it at the primes of `s`, and the integer `z` of `E` makes every
  -- imaginary part positive.
  let F : Subfield E := maximalRealSubfield E
  obtain ⟨γ, -, hγ_sq, hγ_star, -⟩ :=
    HasEnoughRootsOfUnity.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  obtain ⟨c, μ, hμ, a, ha, h_one⟩ :=
    exists_mem_differentIdeal_mem_dual_smul_add_mul_eq_one (K := F) hs
  obtain ⟨z, hz⟩ := exists_forall_lt_im_Φ (E := E) fun v ↦ -(Φ v (a * γ : E)).im / (2 * s)
  refine ⟨a * γ + ↑(s * (z - star z)), μ • γ * (z - star z) + c • 1,
    star_mul_add_natCast_mul_sub_star a hγ_star s z, fun v ↦ ?_, ?_,
    γ * algebraMap _ _ μ, ?_, algebraMap_natCast_mul_sub_one_eq_smul h_one hγ_sq z⟩
  · -- `Im (Φ v ξ)` is `Im (Φ v (a γ)) + 2 s Im (Φ v z)`, which the choice of `z` makes positive.
    rw [map_add, Complex.add_im, im_Φ_natCast_mul_sub_star]
    have h_mul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mp (hz v)
    linarith
  · -- `ξ` lies in the inverse different of `E`: `a γ` does by transitivity, the rest is integral.
    exact forall_ψf_mul_eq_one_of_mem_dual (Submodule.add_mem _
      (smul_mem_dual_one ℤ ℚ F (𝓞 F) (𝓞 E) E ha (one_le_dual_one (𝓞 F) F (coe_mem_one _ γ)))
      (one_le_dual_one ℤ ℚ (coe_mem_one _ _)))
  · -- Transitivity of the different; the relative different of `E / F` is trivial.
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E)]
    have hγ_mem : γ ∈ differentIdeal (𝓞 F) (𝓞 E) := by simp [F]
    exact Ideal.mul_mem_mul hγ_mem (Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 E)) hμ)

/-- For an embedding `σ` of `E ⊇ QuadField d`, some CM type picks `σ` at its base place and, at
every other place, an embedding whose restriction to `QuadField d` differs from that of `σ`. -/
lemma exists_cmBase_restrict_ne {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] [HasEnoughRootsOfUnity E 5040] (σ : E →+* ℂ) :
    ∃ Ψ : CMBase E,
      Ψ.Φ Ψ.v₀ = σ ∧
      ∀ v : InfinitePlace E, v ≠ Ψ.v₀ →
        (Ψ.Φ v).comp (algebraMap (QuadField d) E) ≠
          (Ψ.Φ Ψ.v₀).comp (algebraMap (QuadField d) E) := by
  classical
  let i : QuadField d →+* E := algebraMap (QuadField d) E
  -- Pick `σ` at `mk σ`, and elsewhere conjugate `v.embedding` when it agrees with `σ` on
  -- `QuadField d`.
  let Φfun (v : InfinitePlace E) : E →+* ℂ :=
    if v = mk σ then σ
    else if v.embedding.comp i = σ.comp i then star v.embedding else v.embedding
  have hmk (v : InfinitePlace E) : mk (Φfun v) = v := by
    dsimp only [Φfun]
    split_ifs with h1 _
    · exact h1.symm
    · exact (mk_eq_iff.mpr (.inr rfl)).symm.trans (mk_embedding v)
    · exact mk_embedding v
  have h_star_ne (f : E →+* ℂ) : (star f).comp i ≠ f.comp i :=
    IsTotallyComplex.complexEmbedding_not_isReal (f.comp i)
  refine ⟨{ v₀ := mk σ, Φ := Φfun, mk_Φ := hmk }, ite_eq_left rfl, fun v hv ↦ ?_⟩
  change (Φfun v).comp i ≠ (Φfun (mk σ)).comp i
  dsimp only [Φfun]
  rw [ite_eq_left rfl]
  split_ifs with h1 h_eq
  · exact absurd h1 hv
  · exact h_eq ▸ h_star_ne v.embedding
  · exact h_eq

/-- On integers, the map `𝓞 (QuadField d) → 𝓞 E` induced by the inclusion is the algebra map. -/
private lemma mapRingHom_algebraMap_eq {d : ℕ} {E : Type} [Field E]
    [HasQuadSubfield d E] :
    RingOfIntegers.mapRingHom (algebraMap (QuadField d) E) = algebraMap (𝓞 (QuadField d)) (𝓞 E) :=
  rfl

/-- PEL data with `β = (1 + √-d) / 2` are good at a place `w` that is safe for their level
(`New.Variety.IsSafe`) and contains neither `D.paddedNorm` nor the order of `D.dualTorsion`. -/
lemma pel_good_of_safe {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [HasEnoughRootsOfUnity E 5040] (D : PEL E)
    (hβ : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)) {w : FinPlace E}
      (hw : IsSafe D.level w)
    (hr_notMem : ↑D.paddedNorm ∉ w.asIdeal) (hT_notMem : ↑(Nat.card D.dualTorsion) ∉ w.asIdeal) :
    D.IsGoodAt w.asIdeal := by
  -- Let `u` be the split place of `QuadField d` below `w`, of prime norm `p = u.q`, containing
  -- `betaK d - b`; a second place `v` of `E` lies over `u`.
  obtain ⟨h_split, hw𝔑, h_conj𝔑⟩ := hw
  let u : FinPlace (QuadField d) := w.below (QuadField d)
  obtain ⟨v, hv_below, hv_ne, -⟩ := h_split.exists_place_above_ne w w
  obtain ⟨hp, h_over⟩ :
      u.q.Prime ∧ ∀ u' : FinPlace (QuadField d), u' = u ∨ u' = star u ↔ ↑u.q ∈ u'.asIdeal :=
    h_split.isSplit_and_prime_q.2
  obtain ⟨b, hb, h_coprime⟩ :
      ∃ b : ℤ, betaK d - b ∈ u.asIdeal ∧ IsCoprime (betaK d - b) (star (betaK d - b)) := h_split
  have h_star : star D.β = 1 - algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d) := by
    simpa [hβ] using D.star_beta
  have hp_mem : ↑u.q ∈ u.asIdeal := (h_over u).mp (.inl rfl)
  have hp_mem_w : (u.q : 𝓞 E) ∈ w.asIdeal := by simpa [u] using hp_mem
  refine ⟨⟨hr_notMem, hT_notMem⟩, u.q, b, hp, hp_mem_w, ?hβ_sub_mem, ?h_coprime_star, ?_, v,
    mt v.ext hv_ne, ?h_mem_v⟩
  case hβ_sub_mem => simpa [hβ, u, mapRingHom_algebraMap_eq] using hb
  case h_coprime_star => simpa [h_star, ← hβ] using h_coprime.map (algebraMap _ (𝓞 E))
  case h_mem_v => simpa [u, ← hv_below, hβ, mapRingHom_algebraMap_eq] using And.intro hp_mem hb
  -- No prime `P` contains both the level and `w * (p, star β - b)`.
  refine (coprime_of_no_prime_ge fun P h𝔑P h_prod hP ↦ ?_).sup_eq
  simp only [Submodule.span_singleton_le_iff_mem, span_insert, hP.mul_le, sup_le_iff] at h𝔑P h_prod
  obtain h_le | ⟨_, hbP⟩ := h_prod
  · exact hw𝔑 (by rwa [← w.isMaximal.eq_of_le hP.ne_top' h_le] at h𝔑P)
  -- `P` lies over `u` or `star u`, and not over `u`: `betaK d - b` is prime to its conjugate.
  let P' : FinPlace E := ⟨P, hP, fun h_bot ↦ D.level_ne_zero (h_bot.le h𝔑P)⟩
  obtain h_eq | h_eq : P'.below (QuadField d) = u ∨ P'.below (QuadField d) = star u :=
    (h_over _).mpr (by simpa)
  · have h_star_mem : star (betaK d - b) ∈ u.asIdeal := by
      simpa [u, ← h_eq, h_star, mapRingHom_algebraMap_eq] using hbP
    exact IsPrime.notMem_of_isCoprime_of_mem h_coprime hb h_star_mem
  · exact h_conj𝔑 P' h_eq h𝔑P

section

variable {E : Type} [Field E] [NumberField E]

/-- If `ξ` lies in the inverse different, the `r`-torsion vectors are isotropic for the pairing
`ψf (r ^ 2 ξ yᴴ x)`. -/
lemma ψf_xiForm_eq_one_of_torsionClass_eq_zero [IsCMField E] {m : Type} [Fintype m] {ξ : E}
    (hξ : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) {r : ℕ} {x y : m → 𝔸f E}
    (hx : torsionClass (r • x) = 0) (hy : torsionClass (r • y) = 0) :
    ψf E (xiForm (r ^ 2 * ξ) x y) = 1 := by
  have h_int : star (r • y) ⬝ᵥ r • x ∈ Ô E := sum_mem fun i _ ↦
    mul_mem (star_mem_Ô (torsionClass_eq_zero.mp hy i)) (torsionClass_eq_zero.mp hx i)
  have heq : xiForm (r ^ 2 * ξ) x y = (star (r • y) ⬝ᵥ r • x) * algebraMap E (𝔸f E) ξ := by
    simp only [xiForm, dotProduct, Pi.star_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
      star_mul, star_natCast, map_mul, map_pow, map_natCast, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact hξ _ h_int

/-- If a subgroup `T` of `AdelicTorsion E m` is killed by `κ : 𝓞 E`, then every prime dividing
`Nat.card T` divides `Ideal.absNorm (span {κ})`. -/
private lemma dvd_absNorm_of_dvd_card_of_le_torsionBySet {m : Type} [Fintype m] {κ : 𝓞 E}
    {T : AddSubgroup (AdelicTorsion E m)}
    (hT : T ≤ (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E m) (span {κ})).toAddSubgroup)
    {p : ℕ} (hp : p.Prime) (hpT : p ∣ Nat.card T) :
    p ∣ Ideal.absNorm (span {κ}) := by
  by_cases h_bot : span {κ} = ⊥
  · simp [h_bot]
  · have h_dvd : Nat.card T ∣ Ideal.absNorm (span {κ}) ^ Fintype.card m :=
      (T.card_dvd_of_le hT).trans (card_torsionBySet_adelicTorsion (n := m) h_bot).dvd
    exact hp.dvd_of_dvd_pow (hpT.trans h_dvd)

/-- A group of torsion vectors killed by `(s c - 1) (s + 1) ^ 2` has order prime to `s`. -/
lemma coprime_card_of_le_torsionBySet {m : Type} [Fintype m] {s : ℕ} {c : 𝓞 E}
    {T : AddSubgroup (AdelicTorsion E m)}
    (hT :
      T ≤ (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E m)
          (span {(s * c - 1) * (s.succ : 𝓞 E) ^ 2})).toAddSubgroup) :
    s.Coprime (Nat.card T) := by
  -- The order of `T` divides a power of the norm of `κ`, and that norm is prime to `s`.
  set κ : 𝓞 E := (s * c - 1) * (s.succ : 𝓞 E) ^ 2 with hκ
  refine coprime_of_dvd fun p hp hps hpT ↦ ?_
  have h_norm : p ∣ Ideal.absNorm (span {κ}) :=
    dvd_absNorm_of_dvd_card_of_le_torsionBySet hT hp hpT
  -- Take a prime `P ∣ κ` over `p`. As `p ∣ s`, `s ∈ P`, so `κ ≡ -1` modulo `P`; yet `κ ∈ P`.
  obtain ⟨P, hP_max, hP_under, hPκ⟩ : ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ under ℤ P = span {(p : ℤ)} ∧
    P ∣ span {κ} := exists_isMaximal_dvd_of_dvd_absNorm' hp _ h_norm
  have hs_zero : (s : 𝓞 E ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    simpa [← Int.ofNat_dvd, ← mem_span_singleton (α := ℤ), ← hP_under] using hps
  have hκ_neg_one : Ideal.Quotient.mk P κ = -1 := by
    rw [hκ, map_mul, map_sub, map_mul, map_natCast, map_one, map_pow, map_natCast,
      Nat.cast_succ, hs_zero, zero_mul, zero_sub, zero_add, one_pow, mul_one]
  have hκ_zero : Ideal.Quotient.mk P κ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.dvd_span_singleton.mp hPκ)
  exact neg_ne_zero.mpr one_ne_zero (hκ_neg_one.symm.trans hκ_zero)

section

variable [IsCMField E]

/-- Let `ξ` be purely imaginary (`star ξ = -ξ`) and lie in the inverse different, and let `r : ℕ`.
The pairing `ψf (r ^ 2 ξ yᴴ x)` on `Fin n → 𝔸f E` is alternating and the `r`-torsion vectors are
isotropic for it, so they lie in a subgroup `Λ` that is its own annihilator. -/
private lemma exists_lagrangian_xiForm {n r : ℕ} {ξ : E} (hξ_star : star ξ = -ξ)
    (hξ_int : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) :
    ∃ Λ : AddSubgroup (Fin n → 𝔸f E),
      {x : Fin n → 𝔸f E | torsionClass (r • x) = 0} ⊆ (Λ : Set (Fin n → 𝔸f E)) ∧
      ∀ x : Fin n → 𝔸f E, x ∈ Λ ↔ ∀ y ∈ Λ, ψf E (xiForm (r ^ 2 * ξ) x y) = 1 := by
  have h_alt (x : Fin n → 𝔸f E) : ψf E (xiForm (r ^ 2 * ξ) x x) = 1 := by
    -- `star` changes the sign of the value on `(x, x)`, and `ψf_inv_two_mul_add_star` averages over
    -- `star`.
    simp [← ψf_inv_two_mul_add_star, hξ_star, ← Matrix.star_dotProduct, xiForm]
  refine exists_lagrangian (fun x y : Fin n → 𝔸f E ↦ ψf E (xiForm (r ^ 2 * ξ) x y)) ?_ h_alt
    {x | torsionClass (r • x) = 0} ?_
  · -- the pairing is bimultiplicative
    simp [xiForm, mul_sub, AddChar.map_sub_eq_div]
  · intro x hx y hy _
    exact .inl (ψf_xiForm_eq_one_of_torsionClass_eq_zero hξ_int hx hy)

/-- The vectors `x` that pair trivially with every integral vector under `ψf (ξ zᴴ x)`: the dual of
the integral vectors for this pairing. -/
private noncomputable def dualOfIntegral (n : ℕ) (ξ : E) : AddSubgroup (Fin n → 𝔸f E) :=
  ofSub {x : Fin n → 𝔸f E | ∀ z : Fin n → 𝔸f E, torsionClass z = 0 → ψf E (xiForm ξ x z) = 1}
    ⟨0, by simp [xiForm]⟩
    (by simp +contextual [← sub_eq_add_neg, xiForm, mul_sub, AddChar.map_sub_eq_div])

/-- The dual group `T` of `ξ`: the classes in `AdelicTorsion E (Fin n)` of the vectors that pair
trivially with every integral vector under `ψf (ξ zᴴ x)`, that is, the dual of the integral vectors
modulo the integral vectors. The PEL data built below with the form `ξ` take it as their
`New.PEL.dualTorsion`. -/
private noncomputable abbrev dualTorsionOfIntegral (n : ℕ) (ξ : E) :
    AddSubgroup (AdelicTorsion E (Fin n)) :=
  (dualOfIntegral n ξ).map torsionClass.toAddMonoidHom

/-- Let `m` lie in the different of `E` with `m ξ = s c - 1`. Then `(s c - 1) r ^ 2` kills the image
in `AdelicTorsion E (Fin n)` of the dual of the integral vectors for `ψf (r ^ 2 ξ zᴴ x)`. -/
private lemma dualTorsionOfIntegral_le_torsionBySet {n s r : ℕ} {ξ : E} {c m : 𝓞 E}
    (hm : m ∈ differentIdeal ℤ (𝓞 E)) (hmξ : algebraMap (𝓞 E) E (s * c - 1) = m • ξ) :
    dualTorsionOfIntegral n ((r : E) ^ 2 * ξ) ≤
      (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E (Fin n))
        (span {(s * c - 1) * (r : 𝓞 E) ^ 2})).toAddSubgroup := by
  rintro _ ⟨x, hx, rfl⟩
  refine (Submodule.torsionBySet_span_singleton_eq _).ge (torsionClass_eq_zero.mpr fun l ↦ ?_)
  simp_rw [mul_smul, ← algebraMap_smul E (_ - _), hmξ, smul_assoc]
  refine forall_ψf_mul_eq_one_iff.mp (fun u hu ↦ ?_) m hm
  -- Pair `x` with the integral vector that has `star u` at the index `l`.
  have h_int : torsionClass (Pi.single l (star u)) = 0 :=
    torsionClass_eq_zero.mpr fun k ↦ by
      by_cases h : k = l
      · subst h
        rw [Pi.single_eq_same]
        exact star_mem_Ô hu
      · rw [Pi.single_eq_of_ne h]
        exact Subring.zero_mem _
  simpa [smul_def, mul_left_comm, mul_assoc, xiForm] using hx _ h_int

end

end

/-- A purely imaginary `ξ` (`star ξ = -ξ`) has real part `0` under every embedding `Φ v` of the
CM type. -/
private lemma re_Φ_eq_zero_of_star_eq_neg {E : Type} [Field E] [CMType E] {ξ : E}
    (hξ_star : star ξ = -ξ) (v : InfinitePlace E) : (Φ v ξ).re = 0 := by
  have h_conj : (Φ v (star ξ)).re = (Φ v (-ξ)).re := by rw [hξ_star]
  exact self_eq_neg.mp (by simpa using h_conj)

/-- If `Φ v` and `Φ v₀` restrict to different embeddings of `QuadField d`, the two restrictions
are complex conjugate. -/
private lemma conjugate_comp_eq_of_comp_ne {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] {v : InfinitePlace E}
    (h_ne : (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E)) :
    ComplexEmbedding.conjugate ((Φ v).comp (algebraMap (QuadField d) E)) =
      (Φ v₀).comp (algebraMap (QuadField d) E) := by
  -- both restrictions give the one infinite place of `QuadField d`
  have h_mk : InfinitePlace.mk ((Φ v).comp (algebraMap (QuadField d) E)) =
      InfinitePlace.mk ((Φ v₀).comp (algebraMap (QuadField d) E)) := by
    subsingleton
  exact (mk_eq_iff.mp h_mk).resolve_left h_ne

/-- PEL data `D` as `exists_pel` supplies them at the level `𝔑`: rank `n`, level `𝔑`,
`β = (1 + √-d) / 2`, and good reduction (`New.PEL.IsGoodAt`) at every place `w` that is safe for
`𝔑` (`New.Variety.IsSafe 𝔑 w`). -/
structure IsSafeGoodPEL (d n : ℕ) {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] (𝔑 : 𝓞 E) (D : PEL E) : Prop where
  /-- The data have rank `n`. -/
  rank_eq : D.rank = n
  /-- The data have level `𝔑`. -/
  level_eq : D.level = 𝔑
  /-- The element `β` of the data is the image of `(1 + √-d) / 2`. -/
  beta_eq : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)
  /-- The data are good at every place that is safe for the level. -/
  isGoodAt_of_isSafe : ∀ w : FinPlace E, IsSafe 𝔑 w → D.IsGoodAt w.asIdeal

/-- The image `β` in `𝓞 E` of `(1 + √-d) / 2` satisfies `star β = 1 - β`. -/
lemma star_algebraMap_betaK {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] :
    star (algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)) =
      1 - algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d) := by
  apply RingOfIntegers.ext
  change star (algebraMap (QuadField d) E (betaK d)) = 1 - algebraMap (QuadField d) E (betaK d)
  rw [← map_star_CM, ← coe_star_ringOfIntegers, star_betaK]
  simp

/-- The image `β` in `E` of `(1 + √-d) / 2` is not real: `star β ≠ β`. -/
lemma star_coe_algebraMap_betaK_ne_self {d : ℕ} {E : Type} [Field E] [NumberField E]
    [IsCMField E] [HasQuadSubfield d E] :
    star ((algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d) : 𝓞 E) : E) ≠
      (algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d) : E) := fun h ↦ by
  have hβ : star (betaK d) = betaK d := by
    refine RingOfIntegers.ext ((algebraMap (QuadField d) E).injective ?_)
    rwa [coe_star_ringOfIntegers, map_star_CM]
  rw [star_betaK] at hβ
  have h0 : sqrtNegDInt d = 0 := by
    rw [sqrtNegDInt]
    linear_combination -hβ
  simpa [h0, NeZero.ne] using sqrtNegDInt_sq d

/-- If `Φ v` and `Φ v₀` restrict to different embeddings of `QuadField d`, then `Φ v` takes the
image `β` of `(1 + √-d) / 2` to `Φ v₀ (star β)`. -/
lemma Φ_algebraMap_betaK_eq_of_comp_ne {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] {v : InfinitePlace E}
    (h_ne : (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E)) :
    Φ v (algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d) : E) =
      Φ v₀ (star ((algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d) : 𝓞 E) : E)) := by
  -- The two restrictions are conjugate. Evaluate this at β itself.
  rw [map_star_complex (Φ v₀)]
  apply star_injective
  rw [star_star]
  exact DFunLike.congr_fun (conjugate_comp_eq_of_comp_ne h_ne) (betaK d).val

/-- A subgroup of `m → 𝔸f E` that contains the integral vectors is the preimage under
`torsionClass` of its image. -/
lemma torsionClass_mem_map_iff {E : Type} [Field E] [NumberField E] {m : Type}
    (A : AddSubgroup (m → 𝔸f E)) (hA : ∀ x, torsionClass x = 0 → x ∈ A) (x : m → 𝔸f E) :
    torsionClass x ∈ A.map torsionClass.toAddMonoidHom ↔ x ∈ A :=
  SetLike.ext_iff.1 (A.comap_map_eq_self (f := torsionClass.toAddMonoidHom) hA) x

/-- If `r ^ l • t ∈ T` with `l ≤ k`, then `t` is killed by every multiple of `r ^ k * #T`. -/
lemma mem_torsionBy_of_pow_smul_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : AddSubgroup M} {r k l : ℕ} {a : R} (hl : l ≤ k)
    (ha : ((r ^ k * Nat.card T : ℕ) : R) ∣ a) {t : M} (ht : r ^ l • t ∈ T) :
    t ∈ Submodule.torsionBy R M a := by
  -- `r ^ l * #T` kills `t`, and it divides `a`.
  apply Submodule.torsionBy_le_torsionBy_of_dvd _ _
    ((mul_dvd_mul_right (pow_dvd_pow r hl) (Nat.card T)).natCast.trans ha)
  simpa [-cast_mul, cast_smul_eq_nsmul, mul_nsmul] using nsmul_relIndex_mem ⊥ ht

/-- PEL data with `β = (1 + √-d) / 2` whose level is divisible by `D.paddedNorm` and by the order
of `D.dualTorsion` are good at every place that is safe for their level. -/
lemma isGoodAt_of_isSafe_of_dvd {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [HasEnoughRootsOfUnity E 5040] (D : PEL E)
    (hβ : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d))
    (hr : (D.paddedNorm : 𝓞 E) ∣ D.level) (hT : (Nat.card D.dualTorsion : 𝓞 E) ∣ D.level)
    {w : FinPlace E} (hw : IsSafe D.level w) : D.IsGoodAt w.asIdeal := by
  -- The level is not in `w`, so neither are its divisors.
  obtain ⟨-, h𝔑_notMem, -⟩ := id hw
  exact pel_good_of_safe D hβ hw (fun h ↦ h𝔑_notMem (w.asIdeal.mem_of_dvd hr h))
    (fun h ↦ h𝔑_notMem (w.asIdeal.mem_of_dvd hT h))

/-- Assemble a `PEL E` structure of rank `n` and `β = (1 + √-d) / 2` from a chosen scale `r ≥ 3`,
a purely imaginary `ξ` in the inverse different with positive imaginary parts at all infinite
places, a Lagrangian `Λ` containing the `r`-torsion, and a degree bound `j` for the dual group `T`
of `r ^ 2 ξ`, and verify that it is good at every place safe for a nonzero level `𝔑` divisible by
`r ^ (j + 1) #T`. -/
private lemma exists_isSafeGoodPEL_of_dualTorsion (n : ℕ) {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [NeZero n] [HasEnoughRootsOfUnity E 5040]
    (h_restrict : ∀ v : InfinitePlace E, v ≠ v₀ →
      (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E))
    {r j : ℕ} (hr : 3 ≤ r) {ξ : E} (hξ_star : star ξ = -ξ) (hξ_im : ∀ v, 0 < (Φ v ξ).im)
    (hξ_int : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) {Λ : AddSubgroup (Fin n → 𝔸f E)}
    (hΛ_tors : {x : Fin n → 𝔸f E | torsionClass (r • x) = 0} ⊆ (Λ : Set (Fin n → 𝔸f E)))
    (hΛ : ∀ x : Fin n → 𝔸f E, x ∈ Λ ↔ ∀ y ∈ Λ, ψf E (xiForm (r ^ 2 * ξ) x y) = 1)
    (h_odd : Odd (Nat.card (dualTorsionOfIntegral n (r ^ 2 * ξ))))
    (hj : IsCutDegree (dualTorsionOfIntegral n (r ^ 2 * ξ)) j r
      (thetaRanks (dualTorsionOfIntegral n (r ^ 2 * ξ)) r))
    (h_pad_one : HasPadding E r 1)
    (h_pad_beta : HasPadding E r (algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)))
    {𝔑 : 𝓞 E} (h𝔑 : 𝔑 ≠ 0)
    (hN : ((r ^ j.succ * Nat.card (dualTorsionOfIntegral n (r ^ 2 * ξ)) : ℕ) : 𝓞 E) ∣ 𝔑) :
    ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by
  let β : 𝓞 E := algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)
  let T : AddSubgroup (AdelicTorsion E (Fin n)) := dualTorsionOfIntegral n (r ^ 2 * ξ)
  have h_tors {x : Fin n → 𝔸f E} (hx : torsionClass x = 0) : torsionClass (r • x) = 0 := by
    rw [map_nsmul, hx, smul_zero]
  let D : PEL E :=
    { β, level := 𝔑, paddedNorm := r, dualTorsion := T, ξ := r ^ 2 * ξ, rank := n
      exponentBound := j
      lagrangian := Λ.map torsionClass.toAddMonoidHom
      star_beta := star_algebraMap_betaK, level_ne_zero := h𝔑, odd_card := h_odd, nonempty := ⟨0⟩
      three_le_paddedNorm := hr
      isCutDegree := hj
      mem_torsionBy_level := fun _ hl _ ↦ mem_torsionBy_of_pow_smul_mem hl.step hN
      mem_dualTorsion := torsionClass_mem_map_iff (dualOfIntegral n (r ^ 2 * ξ)) fun x hx z hz ↦
        ψf_xiForm_eq_one_of_torsionClass_eq_zero hξ_int (h_tors hx) (h_tors hz)
      mem_lagrangian := by
        simpa only [torsionClass_mem_map_iff Λ fun x hx ↦ hΛ_tors (h_tors hx)] using hΛ
      torsion_mem_lagrangian := Quot.ind fun x hx ↦ ⟨x, hΛ_tors hx, rfl⟩
      hasPadding_one := h_pad_one
      hasPadding_beta := h_pad_beta
      xi_im_pos v := by
        simpa [sq, re_Φ_eq_zero_of_star_eq_neg hξ_star] using
          mul_pos (mul_pos (by positivity : (0 : ℝ) < r) (by positivity : (0 : ℝ) < r)) (hξ_im v)
      xi_re_eq_zero v := by simp [sq, re_Φ_eq_zero_of_star_eq_neg hξ_star]
      emb_beta_eq_of_ne v hv := Φ_algebraMap_betaK_eq_of_comp_ne (h_restrict v hv)
      emb_star_beta_ne := fun h ↦ star_coe_algebraMap_betaK_ne_self (RingHom.injective _ h) }
  -- `r` and `#T` divide `N`, which divides the level.
  exact ⟨D, rfl, rfl, rfl, fun w hw ↦ isGoodAt_of_isSafe_of_dvd D rfl
    (((dvd_pow_self r (Nat.succ_ne_zero j)).mul_right _).natCast.trans hN)
    ((dvd_mul_left _ _).natCast.trans hN) hw⟩

/-- Let the CM type of `E` pick, at every infinite place `v ≠ v₀`, an embedding whose restriction to
`QuadField d` differs from that of `Φ v₀`. Then for a finite set `B` of places some `N ≠ 0` lies in
no place of `B`, and every nonzero level `𝔑` divisible by `N` carries PEL data of rank `n` that are
good at every place safe for `𝔑` (`IsSafeGoodPEL`). -/
private lemma exists_forall_dvd_exists_isSafeGoodPEL (n : ℕ) {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [NeZero n] [HasEnoughRootsOfUnity E 5040]
    (h_restrict : ∀ v : InfinitePlace E, v ≠ v₀ →
      (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E))
    (B : Finset (FinPlace E)) :
    ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧
      ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → ↑N ∣ 𝔑 → ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by
  -- Take `s` a large factorial, `r = s + 1`, the form `r ^ 2 ξ` with `ξ` from
  -- `exists_star_eq_neg_and_im_pos`, its dual group `T`, a Lagrangian through the `r`-torsion, and
  -- `N = r ^ (j + 1) * #T`. The point is that `#T`, like `r`, is prime to `s`, hence odd and prime
  -- to the norms of the places in `B`.
  let β : 𝓞 E := algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)
  obtain ⟨r₀, h_pad⟩ : ∃ r₀ : ℕ, ∀ r ≥ r₀, HasPadding E r 1 ∧ HasPadding E r β :=
    ((eventually_hasPadding 1).and (eventually_hasPadding β)).exists_forall_of_atTop
  let s : ℕ := (r₀ + B.sup FinPlace.q + 2)!
  have hs_large : r₀ + B.sup FinPlace.q + 2 ≤ s := self_le_factorial _
  let r : ℕ := s.succ
  obtain ⟨ξ, c, hξ_star, hξ_im, hξ_int, m, hm, hmξ⟩ :=
    exists_star_eq_neg_and_im_pos (E := E) (s := s) (by omega)
  -- The `r`-torsion is isotropic for the pairing `ψf (r ^ 2 ξ yᴴ x)`, and lies in a Lagrangian `Λ`.
  obtain ⟨Λ, hΛ_tors, hΛ⟩ := exists_lagrangian_xiForm (n := n) (r := r) hξ_star hξ_int
  -- `T` is the image of the dual of the integral vectors.
  let T : AddSubgroup (AdelicTorsion E (Fin n)) := dualTorsionOfIntegral n (r ^ 2 * ξ)
  -- The integer `(s c - 1) r ^ 2` kills `T`, as `m ξ = s c - 1` with `m` in the different.
  have hT_le : T ≤ (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E (Fin n))
      (span {(s * c - 1) * (r : 𝓞 E) ^ 2})).toAddSubgroup :=
    dualTorsionOfIntegral_le_torsionBySet hm hmξ
  have h_card : s.Coprime (Nat.card T) := coprime_card_of_le_torsionBySet hT_le
  have h_odd : Odd (Nat.card T) :=
    (h_card.of_dvd_left (dvd_factorial two_pos le_add_self)).odd_of_left
  have h_finite : Finite T := (card_pos_iff.mp h_odd.pos).right
  -- `j` is the degree bound that the field `isCutDegree` of `PEL` asks for.
  obtain ⟨j, hj⟩ : ∃ j, IsCutDegree T j r (thetaRanks T r) := (eventually_isCutDegree ..).exists
  obtain ⟨h_pad_one, h_pad_beta⟩ := h_pad r (by omega)
  refine ⟨⟨r ^ j.succ * Nat.card T, mul_pos (pow_pos (Nat.succ_pos _) _) h_odd.pos⟩,
    fun w hw ↦ ?_, fun 𝔑 h𝔑 hN ↦ exists_isSafeGoodPEL_of_dualTorsion n h_restrict (by omega)
      hξ_star hξ_im hξ_int hΛ_tors hΛ h_odd hj h_pad_one h_pad_beta h𝔑 hN⟩
  -- The norm of `w` lies in `w` and divides `s`, which is prime to `N`.
  have h_le : w.q ≤ r₀ + B.sup FinPlace.q + 2 := by
    have := Finset.le_sup (f := FinPlace.q) hw
    omega
  have h_dvd : w.q ∣ s := dvd_factorial w.one_lt_q.le h_le
  have h_coprime : s.Coprime (r ^ j.succ * Nat.card T) :=
    .mul_right (Coprime.pow_right _ (coprime_self_add_right.mpr (coprime_one_right s))) h_card
  exact natCast_notMem_of_coprime (h_coprime.of_dvd_left h_dvd) w.asIdeal.absNorm_mem

/-- Existence of PEL data. Let `d % 4 = 3`, let the CM field `E ⊇ QuadField d = ℚ(√-d)` satisfy
`HasEnoughRootsOfUnity E 5040`, let `n ≠ 0`, `σ` an embedding `E →+* ℂ`, `B` a finite set of places.
Some CM type `Ψ` has `Ψ.Φ Ψ.v₀ = σ` and `Ψ.Φ v ≠ Ψ.Φ Ψ.v₀` on `QuadField d` for `v ≠ Ψ.v₀`, and some
`N ≠ 0` in no place of `B` is such that every nonzero level `𝔑` divisible by `N` carries PEL data as
in `IsSafeGoodPEL`: rank `n`, `β = (1 + √-d) / 2`, good at every place safe for `𝔑`. -/
lemma exists_pel (n : ℕ) {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] [NeZero n] [HasEnoughRootsOfUnity E 5040] (σ : E →+* ℂ)
    (B : Finset (FinPlace E)) :
    ∃ Ψ : CMBase E,
      (Ψ.Φ Ψ.v₀ = σ ∧
       ∀ v : InfinitePlace E, v ≠ Ψ.v₀ →
         (Ψ.Φ v).comp (algebraMap (QuadField d) E) ≠
           (Ψ.Φ Ψ.v₀).comp (algebraMap (QuadField d) E)) ∧
      ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧
        ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → ↑N ∣ 𝔑 → ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by
  obtain ⟨Ψ, hΨ_base, hΨ_restrict⟩ := exists_cmBase_restrict_ne (d := d) σ
  exact ⟨Ψ, ⟨hΨ_base, hΨ_restrict⟩, exists_forall_dvd_exists_isSafeGoodPEL n hΨ_restrict B⟩

end New.Variety
