module

import TauCeti.MeasureTheory.Group.OpenSubgroup.Orbital
public import New.Spanning.Frames.BesselVector

/-!
# The orbital integral at the finite places is a Kloosterman sum

Let `𝖴` be the unipotent group `New.Shape.Form.besselU` over a finite place, or a product of finite
places, let `K(M)` be the principal congruence subgroup of a level `M`, and let `ψ_𝖴` be the
character of `𝖴`. The finite Bessel function `χ` is `ψ_𝖴(u)` on `u K(M)` and zero off `𝖴 K(M)`.

* `New.Floors.PlaceData.kloostermanSum`: the sum of `ψ_𝖴(u) conj ψ_𝖴(u')` over the pairs `u`, `u'`
  in `𝖴 / (𝖴 ∩ K(M))` with `u⁻¹ x u' ∈ s K(M)`.
* `New.Floors.IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply`: the entry
  `(a, b)` of the orbital integral of the finite Bessel vector at `x` is the volume of `K(M)` times
  the Kloosterman sum of `x` at `s = a b⁻¹`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix of `𝔰.ϱ` hyperbolic planes and a middle space with
  Gram matrix `T`. The group `T.G` is its unitary group.
* `New.Floors.PlaceData ι T (m + 1)`: the data of a place. They include the level `M = F.levelUnit`
  and a basis of the middle space made of `m + 2` hyperbolic pairs and orthonormal vectors indexed
  by `ι`.
* `New.Floors.IntegralPlace.IsLargeLatticeData`: these data come from the lattice of vectors
  integral over `P.integers`, with conditions on the rank, the character of the place and the group.
* `New.Floors.IntegralPlace.extendedBesselChar`: the finite Bessel function `χ`.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`: for a group `Z` between `K(M)` and the
  integral points, the vector of the translates of `χ` by the cosets of `K(M)` in `Z`.
* `New.besselOrbitalIntegral μ W x`: the orbital integral of `W(y) ⊗ W(x⁻¹ y)^*` over `y`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Function

namespace New.Floors

open IntegralPlace PlaceData

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype ι]
  [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T (m + 1)}

namespace PlaceData

variable (F) in
/-- The cosets `u (𝖴 ∩ K(M))` in the unipotent group `𝖴 = T.besselU`, where
`K(M) = F.congruenceSubgroup` is the principal congruence subgroup of the place data `F`. In the
type of `F`, `ι` and `m + 1` give the shape of the basis of the middle space in `F`: `m + 2`
hyperbolic pairs and orthonormal vectors indexed by `ι`. -/
abbrev UnipotentCosets : Type := T.besselU ⧸ F.congruenceSubgroup.subgroupOf T.besselU

variable (F) in
open scoped Classical in
/-- The Kloosterman sum of `x` at `s`: the sum of `χ(u) conj χ(u')` over the pairs of cosets
`u`, `u'` in `𝖴 / (𝖴 ∩ K(M))` with `u⁻¹ x u' ∈ s K(M)`, each coset being read through its chosen
representative. Here `𝖴 = T.besselU` is the Bessel unipotent group, `K(M) = F.congruenceSubgroup` is
the principal congruence subgroup of level `M = F.levelUnit`, and
`χ = extendedBesselChar F.levelUnit` is the finite Bessel function, which on `𝖴` is the character
`ψ_𝖴`. -/
def kloostermanSum (x s : T.G) : ℂ :=
  ∑' w : F.UnipotentCosets × F.UnipotentCosets,
    if s⁻¹ * ((w.1.out : T.G)⁻¹ * x * (w.2.out : T.G)) ∈ F.congruenceSubgroup then
      extendedBesselChar F.levelUnit (w.1.out : T.G) * star
        (extendedBesselChar F.levelUnit (w.2.out : T.G))
    else 0

/-- The parameter `s` of the Kloosterman sum is read only through its coset `s K(M)`. -/
lemma kloostermanSum_congr (x : T.G) {s t : T.G}
    (hst : (s : T.G ⧸ F.congruenceSubgroup) = t) : F.kloostermanSum x s = F.kloostermanSum x t := by
  classical
  simp only [kloostermanSum, ← QuotientGroup.eq, hst]

/-- The product of `u⁻¹` and the chosen representative of the unipotent coset of `u` lies in
`F.congruenceSubgroup`. -/
lemma inv_mul_out_mem (u : T.besselU) :
    (u : T.G)⁻¹ * ((u : F.UnipotentCosets).out : T.G) ∈ F.congruenceSubgroup :=
  Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (u : F.UnipotentCosets).out_eq'.symm)

/-- Let `𝖴 = T.besselU` be the Bessel unipotent group (the block upper unitriangular elements of the
unitary group `T.G`) and `K(M) = F.congruenceSubgroup` the principal congruence subgroup of level
`M = F.levelUnit`. Two cosets in `F.UnipotentCosets = 𝖴 / (𝖴 ∩ K(M))` whose chosen representatives
lie in one left coset of `K(M)` in `T.G` are equal. -/
lemma unipotentCosets_eq_of_inv_mul_mem {w w' : F.UnipotentCosets}
    (h_mem : (w.out : T.G)⁻¹ * (w'.out : T.G) ∈ F.congruenceSubgroup) : w = w' := by
  rwa [← w.out_eq', ← w'.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]

end PlaceData

open scoped Classical Pointwise in
/-- For `t` normalizing `F.congruenceSubgroup`, the integral over `T.G` of
`extendedBesselChar F.levelUnit (y * t⁻¹) * star (extendedBesselChar F.levelUnit (x⁻¹ * y))`
against `F.groupMeasure` is `F.groupMeasure.real F.congruenceSubgroup • F.kloostermanSum x t`. -/
private lemma IntegralPlace.IsLargeLatticeData.integral_extendedBesselChar_mul_star_eq
    [hF : P.IsLargeLatticeData F] (x : T.G) {t : T.G}
    (ht : t ∈ Subgroup.normalizer F.congruenceSubgroup) :
    ∫ y : T.G, extendedBesselChar F.levelUnit (y * t⁻¹) *
        star (extendedBesselChar F.levelUnit (x⁻¹ * y)) ∂F.groupMeasure =
      F.groupMeasure.real F.congruenceSubgroup • F.kloostermanSum x t := by
  have hsupp : support (extendedBesselChar F.levelUnit) ⊆
      (T.besselU : Set T.G) * (F.congruenceSubgroup : Set T.G) := fun y hy ↦ by
    obtain ⟨u, hu, huy⟩ := exists_besselU_of_extendedBesselChar_ne_zero hy
    exact ⟨u, hu, u⁻¹ * y, huy, mul_inv_cancel_left u y⟩
  have h := integral_mul_inv_eq_measureReal_smul_orbitalKloostermanSum_of_isOpen
    (μ := F.groupMeasure) unitaryLevel_open_compact.1
    (fun _ _ hk ↦ extendedBesselChar_mul_of_mem_unitaryLevel hk)
    (fun _ _ hk ↦ congrArg star (extendedBesselChar_mul_of_mem_unitaryLevel hk))
    hsupp (fun _ hy ↦ hsupp (star_ne_zero.1 hy)) x ht
  rwa [TauCeti.orbitalKloostermanSum_def] at h

/-- Assume `P.IsLargeLatticeData F`, which says, with `R = P.integers`, that: the form is unimodular
over `R`, and the basis and the level `M = F.levelUnit` are integral;
* the compact set, the close pairs, the positions and the measures of `F` are those given by the
lattice of integral vectors, and some isotropic vector is dual to the last frame vector;
* the rank is large: `ζ_R(m) ^ 𝔰.n ≤ 1 + 2⁻¹ ^ 𝔰.n` for the ideal zeta function `ζ_R`,
`m < 9 * 𝔰.n`, and `ι` has at least `53 * 𝔰.n` elements;
* the character of the place is trivial on traces, and the unitary group `T.G` is unimodular.

Then `μ = F.groupMeasure`, the measure on `T.G` built from `F`, is a Haar measure. Let `Z` be a
group between the principal congruence subgroup `K(M) = F.congruenceSubgroup` and the integral
points, and `a`, `b` cosets of `K(M)` in `Z` whose representatives satisfy `a b⁻¹ ∈ s K(M)`. Let `W`
be the Bessel vector of `Z`, with coordinates `W_a(y) = χ(y a⁻¹)` for the finite Bessel function
`χ = extendedBesselChar F.levelUnit`. Then `∫ W_a(y) conj W_b(x⁻¹ y) dμ(y)` is `μ(K(M))` times the
Kloosterman sum of `x` at `s`. -/
theorem IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply
    [hF : P.IsLargeLatticeData F] (Z : F.IntermediateGroup) (x : T.G) {s : T.G} {a b : Z.Cosets}
    (hab : s⁻¹ * (a.out : T.G) * (b.out : T.G)⁻¹ ∈ F.congruenceSubgroup) :
    besselOrbitalIntegral F.groupMeasure Z.besselVector x (a, b) =
      F.groupMeasure.real F.congruenceSubgroup • F.kloostermanSum x s := by
  let t : T.G := (a.out : T.G) * (b.out : T.G)⁻¹
  have ht : t ∈ Subgroup.normalizer F.congruenceSubgroup :=
    Z.le_normalizer_congruenceSubgroup (mul_mem a.out.property (inv_mem b.out.property))
  have hst : (s : T.G ⧸ F.congruenceSubgroup) = t :=
    QuotientGroup.eq.2 (by simpa [t, mul_assoc] using hab)
  rw [kloostermanSum_congr x hst]
  -- Put `y b` for `y`, reducing to the integral at `t = a b⁻¹`.
  calc
    _ = ∫ y : T.G, extendedBesselChar F.levelUnit (y * (a.out : T.G)⁻¹) *
          star (extendedBesselChar F.levelUnit (x⁻¹ * y * (b.out : T.G)⁻¹)) ∂F.groupMeasure := by
      simp [besselOrbitalIntegral, IntermediateGroup.besselVector]
    _ = ∫ y : T.G, extendedBesselChar F.levelUnit (y * t⁻¹) *
          star (extendedBesselChar F.levelUnit (x⁻¹ * y)) ∂F.groupMeasure := by
      rw [← integral_mul_right_eq_self _ (b.out : T.G)]
      simp only [t, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    _ = _ := hF.integral_extendedBesselChar_mul_star_eq x ht

end New.Floors

end
