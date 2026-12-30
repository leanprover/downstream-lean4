module

import Mathlib.RingTheory.PicardGroup
import TauCeti.LinearAlgebra.Unimodular
public import Lib.Cohomology.PointClass.NoetherNormalization
public import Lib.PadicComparison.HodgeTate.GenericFibre
import Lib.PadicComparison.Descent.TestCovers
import Lib.PadicComparison.Primitive.PeriodCoefficients

/-!
# Projective space as a functor, and injective pull-back along Noether normalisation

Projective space `ℙ^d` over a field `k` is defined as a functor on `k`-algebras. It is the test
variety on which the Hodge–Tate map is shown not to kill the class of a point.

## Main definitions and results

* `New.Variety.projSpace`: `A ↦` unimodular vectors in `A ^ (d + 1)` modulo units of `A`.
* `New.Variety.projSpace.stdChart`, `New.Variety.projSpace.hasAtlas`: the `d + 1` standard charts
  form an atlas.
* `New.Variety.projSpace.lineProductMap`: a map `ℙ^d × ℙ¹ → ℙ^(d+1)`, used for induction on the
  dimension; `New.Variety.projSpace.isUnit_mul_sum_of_mul_eq_zero` and
  `New.Variety.projSpace.exists_eq_map_affinePoint_of_mul_eq_zero` describe the points where all
  its coordinates but the first vanish.
* `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective`: pull-back along the
  projection to `ℙ^d` of a subfunctor of `Y × ℙ^d` that contains the graph of a Noether
  normalisation is injective on cohomology of `p`-adic tests.

Notions from other files:
* `New.Variety.unimodular`: the subfunctor of affine `d`-space of vectors whose entries generate
  the unit ideal.
* `New.Variety.IsCoordsWithUnit L x v`: `v` is a vector of homogeneous coordinates, for the line
  bundle `L`, of the point `x` of `Y`, and some entry of `v` is a unit.
* `New.Variety.CutsOutLocus.IsHomogeneousSolution k g v`: every homogeneous polynomial over `k` that
  vanishes at `g` vanishes at `v`.
* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the values at `g` of the linear forms
  `Λ 0, …, Λ d` satisfy no non-zero homogeneous relation, and the cone of `g` is integral over them.
* `New.Variety.IsTest`: a test ring: reduced, absolutely integrally closed, and any `a`, `b`
  admit an idempotent `e` with `a ∣ e * b` and `b ∣ (1 - e) * a`.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

@[expose] public section

noncomputable section

open CategoryTheory Ideal MvPolynomial MonoidalCategory

/-! ## Projective space as a functor, standard charts and a product map -/

section ProjectiveSpace

open CommAlgCat Fin IsLocalRing Subfunctor Set

variable (k : Type) [Field k] (d : ℕ)

/-! ### Points of projective space -/

/-- Projective `d`-space over `k`: the functor sending `A` to the unimodular vectors in
`A ^ (d + 1)` modulo units of `A`. These are the points of the scheme `ℙ^d` whose line bundle is
trivial; no sheafification is made. -/
def New.Variety.projSpace : CommAlg k ⥤ Type 1 where
  -- Unimodular vectors of length `d + 1`, up to scaling by a unit.
  obj A := Quot ((MulAction.orbitRel Aˣ (Fin (d + 1) → A)).comap
    (·.val.down : @unimodular k _ (d + 1) A → Fin (d + 1) → A))
  -- Vectors that differ by the unit `u` are sent to vectors that differ by the unit `f u`.
  map f := ↾Quot.map (unimodular.toFunctor.map f) fun _ _ ⟨u, h⟩ ↦ ⟨u.map f.hom.toMonoidHom, by
    simpa [Units.smul_def, _root_.funext_iff] using! congr(f ∘ $h)⟩
  map_id _ := by
    ext ⟨⟩
    rfl
  map_comp _ _ := by
    ext ⟨⟩
    rfl

namespace New.Variety.projSpace

variable {k d} {A : CommAlg k} {v w : Fin (d + 1) → A} (i : Fin (d + 1))

/-- Over a local ring `A`, a vector whose entries generate the unit ideal has a unit entry. -/
lemma exists_isUnit_of_span_eq_top [IsLocalRing A] (hv : span (Set.range v) = ⊤) :
    ∃ i : Fin (d + 1), IsUnit (v i) := by
  -- Otherwise all entries lie in the maximal ideal, and so does the unit ideal.
  by_contra h_none
  have h_le : span (Set.range v) ≤ maximalIdeal A := by
    simpa [span_le, range_subset_iff] using h_none
  exact (maximalIdeal.isMaximal A).ne_top (eq_top_mono h_le hv)

/-- For `v` in `A ^ (d + 1)` whose entries generate the unit ideal (`h`), the point
`[v 0 : … : v d]` of projective `d`-space. -/
def mk (v : Fin (d + 1) → A) (h : span (Set.range v) = ⊤) : projSpace k d A :=
  Quot.mk _ ⟨{ down := v }, h⟩

/-- The points `[v]` and `[w]` of projective `d`-space agree iff `u • v = w` for a unit `u` of
`A`. -/
lemma mk_eq_mk_iff_exists_unit {hv : span (Set.range v) = ⊤} {hw : span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∃ u : Aˣ, u • v = w :=
  eq_comm.trans Quotient.eq

/-- For unimodular vectors `v` and `w` in `A ^ (d + 1)`, the points `[v]` and `[w]` of projective
`d`-space are equal iff `v a * w b = w a * v b` for all indices `a` and `b`. In other words, all
2 × 2 minors of the matrix with rows `v` and `w` vanish. -/
lemma mk_eq_mk_iff_cross_mul {hv : span (Set.range v) = ⊤} {hw : span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∀ a b : Fin (d + 1), v a * w b = w a * v b := by
  rw [mk_eq_mk_iff_exists_unit]
  simpa only [funext_iff, Pi.smul_apply, Units.smul_def, smul_eq_mul, eq_comm, mul_comm] using
    (TauCeti.forall_mul_eq_mul_iff_exists_units hv hw).symm

/-- For `v` in `A ^ d`, the point of projective `d`-space with coordinate `1` in place `i` and the
entries of `v` in the other places. -/
abbrev affinePoint (v : Fin d → A) : projSpace k d A :=
  mk (i.insertNth 1 v) (span_eq_top_of_isUnit i (by simp))

/-- The point `[v]` lies in the image of the `i`-th standard chart iff `v i` is a unit. The chart
is the point over the polynomial ring with coordinate `1` in place `i` and the variables in
the other places. -/
lemma mk_mem_stdChart_iff {hv : span (Set.range v) = ⊤} :
    mk v hv ∈ Subfunctor.range (pointMap (affinePoint (A := of k (MvPolynomial (Fin d) k)) i X)) A ↔
      IsUnit (v i) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · -- A point of the chart has a representative with `i`-th entry `1`, and `v` is `u` times it.
    obtain ⟨u, hu⟩ :
        ∃ u : Aˣ, u • (φ.down.hom ∘ (i.insertNth 1 X : Fin (d + 1) → MvPolynomial (Fin d) k)) = v :=
      mk_eq_mk_iff_exists_unit.mp hφ
    simp [← hu, Units.smul_def]
  · -- If `v i = u` is a unit, the affine coordinates are the other entries divided by `u`.
    let φ : of k (MvPolynomial (Fin d) k) ⟶ A := ofHom (aeval (u⁻¹ • v ∘ i.succAbove))
    refine ⟨⟨φ⟩, mk_eq_mk_iff_exists_unit.mpr ⟨u, ?_⟩⟩
    simp [φ, i.forall_iff_succAbove, ← hu, Units.smul_def, _root_.funext_iff]

/-! ### The map `ℙ^d × ℙ¹ → ℙ^(d+1)` -/

section LineProductLocal

variable [CharZero k] [IsLocalRing A] {u : Fin 2 → A} (hv : span (Set.range v) = ⊤)
  (hu : span (Set.range u) = ⊤) (h_mul_eq_zero : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0)

include hv hu h_mul_eq_zero

/-- Let `v`, `u` be unimodular vectors over a local algebra over a field of characteristic `0`, with
`(u 1 - i * u 0) * v i = 0` for all `i`. Then for some `j`, `v j` and `u 0` are units,
`j * u 0 = u 1`, and `v i = 0` for `i ≠ j`. -/
private lemma exists_isUnit_coord_of_mul_eq_zero :
    ∃ j : Fin (d + 1), IsUnit (v j) ∧ IsUnit (u 0) ∧ j * u 0 = u 1 ∧ ∀ i ≠ j, v i = 0 := by
  -- In a local ring some coordinate `v j` is a unit, which forces `u = [1 : j]`.
  -- As `i - j` is invertible in `k` for `i ≠ j`, all other `v i` vanish.
  obtain ⟨j, hj⟩ := exists_isUnit_of_span_eq_top hv
  have hu1 : j * u 0 = u 1 := (sub_eq_zero.mp (hj.mul_left_eq_zero.mp (h_mul_eq_zero j))).symm
  -- `u 0` divides `u 1 = j * u 0`, so it generates the unit ideal.
  have h_le : span (Set.range u) ≤ span {u 0} := by
    simp [span_le, range_subset_iff, mem_span_singleton, ← hu1]
  have hu0 : IsUnit (u 0) := span_singleton_eq_top.mp (eq_top_mono h_le hu)
  refine ⟨j, hj, hu0, hu1, fun i hij ↦ ?_⟩
  -- Put `u 1 = j * u 0` in `h_mul_eq_zero i`: `(j - i) * (u 0 * v i) = 0`, with `j - i` a unit.
  have h_ne : (j : k) - i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (Fin.ext (Nat.cast_injective h)).symm
  have h_unit : IsUnit ((j : A) - i) := by simpa using h_ne.isUnit.map (algebraMap k A)
  refine hu0.mul_right_eq_zero.mp (h_unit.mul_right_eq_zero.mp ?_)
  rw [← h_mul_eq_zero i, ← hu1]
  ring

/-- Let `v`, `u` be unimodular vectors over a local algebra over a field of characteristic `0`,
of lengths `d + 1` and `2`, with `(u 1 - i * u 0) * v i = 0` for all `i`. Then the first
coordinate `u 0 * ∑ i, v i` of `New.Variety.projSpace.lineProductMap` at `([v], [u])` is a unit. -/
lemma isUnit_mul_sum_of_mul_eq_zero :
    IsUnit (u 0 * ∑ i : Fin (d + 1), v i) := by
  -- The sum is `v j`, as the other entries vanish.
  obtain ⟨j, hj, hu0, -, h_zero⟩ := exists_isUnit_coord_of_mul_eq_zero hv hu h_mul_eq_zero
  simpa only [Fintype.sum_eq_single j h_zero] using hu0.mul hj

/-- Let `v`, `u` be unimodular vectors over a local algebra over a field of characteristic `0`, with
`(u 1 - i * u 0) * v i = 0` for all `i`. Then, with the points `affinePoint` taken over `k` and
carried to `A` by `structureMap` (the map `k → A`), for some `j` the point `[v]` is the `j`-th
coordinate point and `[u] = [1 : j]`. -/
lemma exists_eq_map_affinePoint_of_mul_eq_zero :
    ∃ j : Fin (d + 1),
      (mk v hv, mk u hu) =
        (projSpace k d ⊗ projSpace k 1).map structureMap (affinePoint j 0, affinePoint 0 ![j]) := by
  obtain ⟨j, hj, hu0, hu1, h_zero⟩ := exists_isUnit_coord_of_mul_eq_zero hv hu h_mul_eq_zero
  refine ⟨j, Prod.ext ?_ ?_⟩
  · -- `v` is `v j` times the `j`-th coordinate vector, as its other entries vanish.
    change mk v hv = (projSpace k d).map structureMap (affinePoint j 0)
    refine (mk_eq_mk_iff_exists_unit.mpr ⟨hj.unit, ?_⟩).symm
    simp [_root_.funext_iff, j.forall_iff_succAbove, h_zero]
  · -- `u` is `u 0` times `(1, j)`.
    change mk u hu = (projSpace k 1).map structureMap (affinePoint 0 ![j])
    refine (mk_eq_mk_iff_exists_unit.mpr ⟨hu0.unit, ?_⟩).symm
    simp [_root_.funext_iff, ← hu1, mul_comm]

end LineProductLocal

variable (k d)

/-- For `i : Fin (d + 1)`, the standard chart of projective `d`-space where the `i`-th coordinate is
invertible, on the polynomial ring in `d` variables. The chart point is `affinePoint i X` with
coordinates `X`. It is injective on points, and its image is open: the locus where the `i`-th
coordinate is a unit. -/
def stdChart : EtaleChart d (projSpace k d) where
  coordRing := of k (MvPolynomial (Fin d) k)
  point := affinePoint i X
  coordinate := X
  etale := by simpa [aeval_X_left] using .containsIdentities _
  injective A φ ψ h := by
    -- The `i`-th coordinate is `1`, so the minors that involve it compare the other coordinates.
    ext j
    simpa using mk_eq_mk_iff_cross_mul.1 h (i.succAbove j) i
  isOpenSubfunctor A := by
    -- The chart is the locus where the `i`-th coordinate is a unit.
    rintro ⟨v⟩
    exact ⟨span {v.val.down i}, fun B φ ↦ (mk_mem_stdChart_iff i).trans (by simp [map_span])⟩

/-- Projective `d`-space has an atlas of dimension `d`: finitely many charts whose images contain
every field-valued point, and for any two points an ideal whose vanishing locus is where they agree.
The standard charts `New.Variety.projSpace.stdChart` contain every field-valued point. Two points
`[v]` and `[w]` agree exactly where all `v a * w b - w a * v b` vanish, so the space is
separated. -/
instance hasAtlas : HasAtlas d (projSpace k d) where
  exists_finite_charts := by
    -- Over a field some coordinate of a unimodular vector is a unit.
    refine ⟨d + 1, stdChart k d, fun K hK ↦ ?_⟩
    let fieldK : Field K := hK.toField
    rintro ⟨⟨⟨v⟩, hv⟩⟩
    exact (exists_isUnit_of_span_eq_top hv).imp fun i ↦ (mk_mem_stdChart_iff i).mpr
  exists_ideal := by
    -- Two points agree where the 2 × 2 minors of their representatives vanish.
    rintro A ⟨⟨⟨v⟩, hv⟩⟩ ⟨⟨⟨w⟩, hw⟩⟩
    refine ⟨⨆ (a) (b), span {v a * w b - w a * v b}, fun B φ ↦ mk_eq_mk_iff_cross_mul.trans ?_⟩
    simp [iSup_le_iff, span_le, RingHom.mem_ker, sub_eq_zero]

/-- In characteristic 0: if `v` and `u` are unimodular, so is the vector with entries
`u 0 * ∑ i, v i` and `(u 1 - i * u 0) * v i`. -/
lemma span_range_cons_mul_eq_top [CharZero k] {u : Fin 2 → A} (hv : span (Set.range v) = ⊤)
    (hu : span (Set.range u) = ⊤) :
    span (Set.range
      (cons (u 0 * ∑ i : Fin (d + 1), v i) fun i : Fin (d + 1) ↦ (u 1 - i * u 0) * v i :
        Fin (d + 2) → A)) = ⊤ := by
  -- It suffices that no map `ψ` to a field kills all entries; if it kills the later entries,
  -- `isUnit_mul_sum_of_mul_eq_zero` says that it sends the first one to a unit.
  refine (eq_top_iff_forall_isField _).mpr fun K ψ hK h_le ↦ ?_
  let fieldK : Field K := hK.toField
  rw [span_le, range_subset_iff] at h_le
  have h_first : ψ (u 0 * ∑ i : Fin (d + 1), v i) = 0 := h_le 0
  have h_rest (i : Fin (d + 1)) : ψ ((u 1 - i * u 0) * v i) = 0 := h_le i.succ
  simp only [map_mul, map_sum, map_sub, map_natCast] at h_first h_rest
  exact (isUnit_mul_sum_of_mul_eq_zero (unimodular.map ψ (a := ⟨v⟩) hv)
    (unimodular.map ψ (a := ⟨u⟩) hu) h_rest).ne_zero h_first

/-- In characteristic `0`, the map `ℙ^d × ℙ¹ → ℙ^(d+1)` that sends `([v], [w 0 : w 1])` to the
point with coordinates `w 0 * ∑ i, v i` and `(w 1 - i * w 0) * v i` for `i = 0, …, d`. -/
def lineProductMap [CharZero k] : projSpace k d ⊗ projSpace k 1 ⟶ projSpace k d.succ where
  app A := ↾fun x ↦ x.1.liftOn₂ x.2
    (fun ⟨⟨v⟩, hv⟩ ⟨⟨w⟩, hw⟩ ↦
      mk (cons (w 0 * ∑ i : Fin (d + 1), v i) fun i ↦ (w 1 - i * w 0) * v i)
        (span_range_cons_mul_eq_top k d hv hw))
    -- Scaling `w`, or `v`, by a unit scales every coordinate by that unit.
    (by
      rintro ⟨⟨v⟩, hv⟩ ⟨⟨w⟩, hw⟩ ⟨⟨w'⟩, hw'⟩ ⟨c, rfl⟩
      refine (mk_eq_mk_iff_exists_unit.mpr ⟨c, funext fun j ↦ ?_⟩).symm
      cases j using Fin.cases <;>
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, cons_zero, cons_succ] <;> ring)
    (by
      rintro ⟨⟨v⟩, hv⟩ ⟨⟨v'⟩, hv'⟩ ⟨⟨w⟩, hw⟩ ⟨c, rfl⟩
      refine (mk_eq_mk_iff_exists_unit.mpr ⟨c, funext fun j ↦ ?_⟩).symm
      cases j using Fin.cases <;>
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, cons_zero, cons_succ,
          ← Finset.mul_sum] <;> ring)
  naturality A B f := by
    ext ⟨⟨v⟩, ⟨w⟩⟩
    refine mk_eq_mk_iff_exists_unit.mpr ⟨1, funext fun j ↦ ?_⟩
    cases j using Fin.cases <;>
      simp only [one_smul, Function.comp_apply, cons_zero, cons_succ, map_mul, map_sum, map_sub,
        map_natCast]

end New.Variety.projSpace

end ProjectiveSpace

/-!
## Injectivity of pull-back along a Noether normalisation

The proof of `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective` is a transfer
argument (`New.Variety.exists_transfer_map`) over the Galois hull
`New.Variety.CutsOutLocus.IsNoetherNormalization.exists_galois_closure`; its two density conditions
are checked near each maximal ideal of a test ring.
-/

section NormalizationPullback

open Function CartesianMonoidalCategory

/-- A test ring `A` over `k` with a prime `m` has a geometric point `κ` that sees `A` near `m`:
finitely many equations that hold under `κ` hold in `A` after multiplication by one element
outside `m`. -/
lemma New.Variety.CutsOutLocus.exists_geometric_point_near_prime {k A : Type} [Field k] [CommRing A]
    [Algebra k A] (hA : IsTest A) (m : Ideal A) [m.IsPrime] :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (κ : A →ₐ[k] K),
      ∀ {σ : Type} [Finite σ] {r s : σ → A},
      (∀ l : σ, κ (r l) = κ (s l)) → ∃ a ∉ m, ∀ l : σ, a * r l = a * s l := by
  -- the local ring at `m` is a valuation ring of an algebraically closed field `K`
  obtain ⟨-, -, K, _, hK, O, _, h_loc⟩ := hA.exists_valuationSubring_atPrime m
  algebraize [(O.subtype.comp (algebraMap A O)).comp (algebraMap k A)]
  -- `κ` is the map `A → O ⊆ K`
  let κ : A →ₐ[k] K := { toRingHom := O.subtype.comp (algebraMap A O), commutes' := fun _ ↦ rfl }
  refine ⟨K, inferInstance, hK, inferInstance, κ, fun {σ} _ r s h_eq ↦ ?_⟩
  -- `r` and `s` agree in the localisation `O` of `A` at `m`
  obtain ⟨⟨a, ha⟩, h_smul⟩ : ∃ a : m.primeCompl, a • r = a • s :=
    (IsLocalizedModule.pi m.primeCompl fun _ ↦ Algebra.linearMap A O).exists_of_eq
      (funext fun l ↦ Subtype.ext (h_eq l))
  exact ⟨a, ha, fun l ↦ congrFun h_smul l⟩

/-- Let `f : k[X] → B` be finite and injective, `A` a test ring (reduced, absolutely integrally
closed, and any `a`, `b` admit an idempotent `e` with `a ∣ e b` and `b ∣ (1 − e) a`) with a prime
`m`, and `w` a point of affine space over `A`. Near `m` the point lifts to `B`: there are `a ∉ m`
and a map of sets `s : B → A` such that, for each `ψ : A → C` that inverts `a`, `ψ ∘ s` is a
`k`-algebra map `v` with `v ∘ f ∘ X = ψ ∘ w`. -/
lemma New.Variety.CutsOutLocus.exists_lift_near_prime {k A B σ : Type} [Field k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Finite σ] (hA : IsTest A) (m : Ideal A) [m.IsPrime]
    {f : MvPolynomial σ k →ₐ[k] B} (h_fin : f.toRingHom.Finite) (h_inj : Function.Injective f)
    (w : σ → A) :
    ∃ a ∉ m, ∃ s : B → A, ∀ (C : CommAlg k) (ψ : A →ₐ[k] C), IsUnit (ψ a) → ∃ v : B →ₐ[k] C,
      v ∘ f ∘ X = ψ ∘ w ∧ ∀ y : B, v y = ψ (s y) := by
  -- Lift the point to `B` at a geometric point `κ` that sees `A` near `m`. The images of
  -- generators of `B` are integral over `A`, so they come from `A`; the finitely many relations
  -- then hold in `A` after multiplication by some `a ∉ m`.
  obtain ⟨K, _, _, _, κ, h_near⟩ := exists_geometric_point_near_prime (k := k) hA m
  obtain ⟨φ, hφ⟩ : ∃ φ : B →ₐ[k] K, φ.comp f = κ.comp (aeval w) :=
    exists_algHom_comp_eq_of_integral f (κ.comp (aeval w)) h_fin.to_isIntegral
      (comap_bot_le_of_injective _ h_inj)
  -- a finite presentation `π` of `B` over `k[X]`, with finitely many relations `rel`
  obtain ⟨N, π, h_surj, rel, h_ker⟩ :=
    (RingHom.FinitePresentation.of_finiteType.mp h_fin.finiteType).out
  -- `π` is a map of algebras over `k[X]`, for the algebra structure on `B` given by `f`; as a map
  -- of `k`-algebras it is the evaluation `q` at the images `y` of the variables
  let algebraB : Algebra (MvPolynomial σ k) B := f.toRingHom.toAlgebra
  let y : Fin N → B := π ∘ X
  let q : MvPolynomial (Fin N) (MvPolynomial σ k) →ₐ[k] B := aevalTower f y
  have h_q (x : MvPolynomial (Fin N) (MvPolynomial σ k)) : q x = π x := by
    rw [aeval_unique π]
    rfl
  replace h_surj : Surjective q := fun b ↦ (h_surj b).imp fun x hx ↦ (h_q x).trans hx
  replace h_ker : span (rel : Set _) = RingHom.ker q.toRingHom := by
    rw [h_ker]
    ext x
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass, h_q]
  -- `y i` is integral over `k[X]`, so `φ (y i)` is integral over the image of `φ ∘ f = κ ∘ aeval w`
  have h_int (i : Fin N) : κ.toRingHom.IsIntegralElem (φ (y i)) := by
    have h_comp : (φ.comp f).toRingHom.IsIntegralElem (φ (y i)) :=
      (h_fin.to_isIntegral (y i)).map _
    rw [hφ] at h_comp
    exact .of_comp h_comp
  -- `A` is absolutely integrally closed, so elements integral over `κ` lie in its range
  have h_range (i : Fin N) : ∃ r : A, κ r = φ (y i) := hA.mem_range_of_isIntegralElem (h_int i)
  choose r hr using h_range
  let θ : MvPolynomial (Fin N) (MvPolynomial σ k) →ₐ[k] A := aevalTower (aeval (R := k) w) r
  have h_comm : κ.comp θ = φ.comp q := by
    ext i : 2
    · simpa only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', θ, q, aevalTower_algebraMap]
        using (AlgHom.congr_fun hφ (X i)).symm
    · simpa only [AlgHom.comp_apply, θ, q, aevalTower_X] using hr i
  have h_rel (x : rel) : κ (θ x) = κ 0 := by
    have hqx : q x.val = 0 := RingHom.mem_ker.mp (h_ker.le (subset_span x.prop))
    calc κ (θ x) = φ (q x.val) := AlgHom.congr_fun h_comm x.val
      _ = 0 := by rw [hqx, map_zero]
      _ = κ 0 := (map_zero κ).symm
  obtain ⟨a, ha, h_mul⟩ : ∃ a ∉ m, ∀ l : rel, a * θ l = a * 0 := h_near h_rel
  refine ⟨a, ha, θ ∘ surjInv h_surj, fun C ψ hψ ↦ ?_⟩
  -- `ψ ∘ θ` kills the relations, since `ψ a` is a unit, and so factors through `q`
  have h_kill : RingHom.ker q.toRingHom ≤ RingHom.ker (ψ.comp θ).toRingHom := by
    rw [← h_ker, span_le]
    intro x hx
    have h_ax : ψ a * ψ (θ x) = 0 := by
      simpa only [mul_zero, map_mul, map_zero] using congrArg ψ (h_mul ⟨x, hx⟩)
    exact hψ.mul_right_eq_zero.mp h_ax
  let v : B →ₐ[k] C := q.liftOfSurjective h_surj (ψ.comp θ) h_kill
  have h_fac (x : MvPolynomial (Fin N) (MvPolynomial σ k)) : v (q x) = ψ (θ x) :=
    q.liftOfSurjective_apply h_surj (ψ.comp θ) h_kill x
  refine ⟨v, funext fun j ↦ ?_, fun x ↦ ?_⟩
  · simpa only [θ, q, aevalTower_C, aeval_X, Function.comp_apply] using h_fac (.C (X j))
  · simpa only [surjInv_eq h_surj x, Function.comp_apply] using h_fac (surjInv h_surj x)

/-- A solution of the homogeneous equations of `g` with a unit coordinate is a coordinate
vector of a point of `Y`. -/
lemma New.Variety.CutsOutLocus.exists_point_of_isUnit_coord {k ι F : Type} [Field k] [Field F]
    {R : CommRingCat} [Algebra R k] [Finite ι] [Algebra k F] {Y : Over (AlgebraicGeometry.Spec R)}
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (CommAlgCat.of k F)}
    {g : ι → F} (hξ : IsCoordsWithUnit L ξ g) {C : CommAlg k} {u : ι → C} {i : ι}
    (hu : IsHomogeneousSolution k g u) (h_unit : IsUnit (u i)) :
    ∃ y : PointsIn Y C, IsCoordsWithUnit L y u := by
  rcases subsingleton_or_nontrivial C with hC | hC
  · -- Over the zero ring, transport the given point along the unique algebra map.
    let f : CommAlgCat.of k F ⟶ C := ConcreteCategory.ofHom (Classical.arbitrary _)
    have h_coords : (fun j ↦ f (g j)) = u := Subsingleton.elim _ _
    exact ⟨ξ.map f, h_coords ▸ hξ.comp f⟩
  · -- The unit coordinate is nonzero, so the solution itself selects the universal chart.
    obtain ⟨D, y, j, G, -, h_rep⟩ := hξ.exists_universal_chart hu h_unit.ne_zero
    obtain ⟨φ, -, hφ⟩ := h_rep hu h_unit
    exact ⟨y.map φ, hφ⟩

/-- The Galois cover of a Noether normalisation, as a functor on `k`-algebras. A point over `A` is
a family `y` of points of `Y` indexed by `G` with a map `v : B → A` of `k`-algebras, such that
`v ∘ b σ` is a coordinate vector of `y σ` with a unit entry for each `σ`, and the values
`v (f (X j))` generate the unit ideal. -/
private def New.Variety.CutsOutLocus.galoisCover {k ι G : Type} [Field k] {R : CommRingCat}
    [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)}
    (L : LineBundle Y.left ι) [Fact (L.IsProjEmbedding Y.hom)] {B : CommAlg k} {d : ℕ}
    (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B) (b : G → ι → B) : CommAlg k ⥤ Type 1 :=
  .mk
    (fun A ↦
      {x : (G → PointsIn Y A) × (B →ₐ[k] A) //
        (∀ σ : G, IsCoordsWithUnit L (x.fst σ) (x.snd ∘ b σ)) ∧
          span (Set.range (x.snd ∘ f ∘ X)) = ⊤})
    fun φ ↦
      ↾fun x ↦
        ⟨(_, φ.hom.comp x.val.snd), fun σ ↦ (x.property.left σ).comp φ,
          unimodular.map φ (a := ⟨_⟩) x.property.right⟩

/-- Let `f` be a `k`-algebra map from the polynomial ring `k[X₀, …, X_d]` to `B`, and write
`f ∘ X` for the images of the variables. Let `m` be a prime of `A`, let `w` generate the unit
ideal of `A`, and let `v` from `B` to the residue field of `m` be the reduction of a map of sets
`s : B → A`, with `v ∘ f ∘ X` the reduction of `w`. If the forms `Λ` take `c` to `f ∘ X`, then for
some `i` the entry `(v ∘ c) i` is nonzero, and so `s (c i) ∉ m`. -/
private lemma New.Variety.CutsOutLocus.exists_coord_notMem {k ι : Type} [Field k]
    {d : ℕ} {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)} {B : CommAlg k}
    {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B} {c : ι → B} (hc : evalForms Λ c = f ∘ X)
    {A : CommAlg k} (m : Ideal A) [hm : m.IsPrime] {w : Fin (d + 1) → A}
    (hw : span (Set.range w) = ⊤) {s : B → A} {v : B →ₐ[k] m.ResidueField}
    (hv : v ∘ f ∘ X = algebraMap A m.ResidueField ∘ w)
    (hv_s : ∀ y : B, v y = algebraMap A m.ResidueField (s y)) :
    ∃ i : ι, s (c i) ∉ m := by
  -- `v ∘ c` does not vanish: otherwise the forms `Λ` vanish there, so the entries of `w` lie
  -- in `m`.
  have h_ne : v ∘ c ≠ 0 := by
    intro h_zero
    have h_forms : v ∘ f ∘ X = 0 := by
      rw [← hc, ← evalForms_map, h_zero]
      simpa only [zero_smul] using evalForms_smul Λ (u := (0 : m.ResidueField)) (v := 0)
    rw [hv] at h_forms
    have h_le : span (Set.range w) ≤ m := by
      rw [span_le, Set.range_subset_iff]
      exact fun j ↦ algebraMap_residueField_eq_zero.mp (congrFun h_forms j)
    exact hm.ne_top (eq_top_mono h_le hw)
  obtain ⟨i, hi⟩ := ne_iff.mp h_ne
  exact ⟨i, fun h_mem ↦ hi ((hv_s _).trans (algebraMap_residueField_eq_zero.mpr h_mem))⟩

/-- Let `L` embed `Y` in projective space, and let `ξ` be an `F`-point of `Y` with coordinates `g`,
some `g i` a unit. Take a prime `m` of a test ring `A`, i.e. `A` is reduced and absolutely
integrally closed, and any `a, b` admit an idempotent `e` with `a ∣ e b` and `b ∣ (1 − e) a`. A
point `[w]` of projective space, with `w` generating the unit ideal, lifts near `m` to the Galois
cover of a Noether normalisation. Here `f : k[X₀, …, X_d] → B` is finite and injective, and each
`b σ` solves the homogeneous equations of `g` and is taken by `Λ` to `f ∘ X`. For some `a ∉ m`,
after every `ψ : A → C` that inverts `a`, there are `v : B → C` with `v ∘ f ∘ X = ψ ∘ w` and points
of `Y` with coordinate vectors `v ∘ b σ`. -/
lemma New.Variety.CutsOutLocus.exists_cover_point_near_prime {k ι F G : Type} [Field k] [Field F]
    [Fintype G] {R : CommRingCat} [Algebra R k] [Finite ι] [Algebra k F]
    {Y : Over (AlgebraicGeometry.Spec R)} {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    {ξ : PointsIn Y (CommAlgCat.of k F)} {g : ι → F} (hξ : IsCoordsWithUnit L ξ g) {d : ℕ}
    {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)} {B : CommAlg k}
    {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B} {b : G → ι → B}
    (hb_hom : ∀ σ : G, IsHomogeneousSolution k g (b σ))
      (hb_forms : ∀ σ : G, evalForms Λ (b σ) = f ∘ X)
    (h_fin : f.toRingHom.Finite) (h_inj : Injective f) {A : CommAlg k} (hA : IsTest A)
    (m : Ideal A) [hm : m.IsPrime] {w : Fin (d + 1) → A} (hw : span (Set.range w) = ⊤) :
    ∃ a ∉ m, ∀ (C : CommAlg k) (ψ : A ⟶ C), IsUnit (ψ a) →
      ∃ (y : G → PointsIn Y C) (v : B →ₐ[k] C),
        (∀ σ : G, IsCoordsWithUnit L (y σ) (v ∘ b σ)) ∧ v ∘ f ∘ X = ψ ∘ w := by
  -- Lift `w` to `B` near `m` through a map of sets `s`. Each `b σ` has an entry `b σ (i σ)` whose
  -- lift does not lie in `m`; where all these lifts are units, each `v ∘ b σ` has a unit entry and
  -- so is a coordinate vector of a point of `Y`.
  obtain ⟨a, ha, s, h_lift⟩ := exists_lift_near_prime hA m h_fin h_inj w
  obtain ⟨v, hv, hv_s⟩ :
      ∃ v : B →ₐ[k] m.ResidueField, v ∘ f ∘ X = algebraMap A m.ResidueField ∘ w ∧
        ∀ y : B, v y = algebraMap A m.ResidueField (s y) :=
    h_lift (.of k m.ResidueField) (IsScalarTower.toAlgHom k A m.ResidueField)
      (isUnit_iff_ne_zero.mpr (mt algebraMap_residueField_eq_zero.mp ha))
  -- In the residue field each `v ∘ b σ` has a nonzero entry, at an index `i σ`; the lift of that
  -- entry does not lie in `m`.
  choose i h_notMem using fun σ : G ↦
    exists_coord_notMem (hb_forms σ) m hw hv hv_s
  refine ⟨a * ∏ σ : G, s (b σ (i σ)), m.primeCompl.mul_mem ha (prod_mem fun σ _ ↦ h_notMem σ),
    fun C ψ h_unit ↦ ?_⟩
  rw [map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_univ_iff] at h_unit
  obtain ⟨ha_unit, h_unit_s⟩ := h_unit
  obtain ⟨v', hv', hv'_s⟩ := h_lift C ψ.hom ha_unit
  have h_unit' (σ : G) : IsUnit (v' (b σ (i σ))) := (hv'_s _).symm ▸ h_unit_s σ
  have h_point (σ : G) : ∃ y : PointsIn Y C, IsCoordsWithUnit L y (v' ∘ b σ) :=
    exists_point_of_isUnit_coord hξ ((hb_hom σ).map v') (h_unit' σ)
  choose y hy using h_point
  exact ⟨y, v', hy, hv'⟩

/-- Near a prime `m` of a test ring `A` (reduced, absolutely integrally closed, and any `a`, `b`
admit an idempotent `e` with `a ∣ e b` and `b ∣ (1 − e) a`), two families of points over one point
of projective space differ by a shift in the finite group `G`, given that `h_conj` says this at
geometric points. If `u • v₀ ∘ f ∘ X = v₁ ∘ f ∘ X` for a unit `u`, and `y₀ σ`, `y₁ σ` are points of
`Y` with coordinate vectors `v₀ ∘ b σ`, `v₁ ∘ b σ`, then for some `a ∉ m` and `τ ∈ G`, `y₀ (τ * ρ)`
and `y₁ ρ` agree after every `ψ : A → C` that inverts `a`. -/
lemma New.Variety.CutsOutLocus.exists_map_mul_eq_map_near_prime {k ι G : Type} [Field k] [Group G]
    [Finite G] {R : CommRingCat} [Algebra R k] [Finite ι] {Y : Over (AlgebraicGeometry.Spec R)}
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} {B : CommAlg k}
    {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B} {b : G → ι → B}
    (h_conj : ∀ {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K),
      u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ))
    {A : CommAlg k} (hA : IsTest A) (m : Ideal A) [m.IsPrime] {y₀ y₁ : G → PointsIn Y A}
    {v₀ v₁ : B →ₐ[k] A} (hy₀ : ∀ σ : G, IsCoordsWithUnit L (y₀ σ) (v₀ ∘ b σ))
    (hy₁ : ∀ σ : G, IsCoordsWithUnit L (y₁ σ) (v₁ ∘ b σ)) {u : Aˣ}
    (hu : u • v₀ ∘ f ∘ X = v₁ ∘ f ∘ X) :
    ∃ a ∉ m, ∃ τ : G, ∀ (C : CommAlg k) (ψ : A ⟶ C), IsUnit (ψ a) → ∀ ρ : G,
      (y₀ (τ * ρ)).map ψ = (y₁ ρ).map ψ := by
  -- At a geometric point `κ` that sees `A` near `m` the coordinate vectors differ by a shift `τ`
  -- (`h_conj`); these finitely many equations then hold in `A` after multiplication by `a ∉ m`.
  obtain ⟨K, _, _, _, κ, h_near⟩ := exists_geometric_point_near_prime (k := k) hA m
  have h_κ : κ u • κ.comp v₀ ∘ f ∘ X = κ.comp v₁ ∘ f ∘ X :=
    funext fun j ↦ by
      simpa only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Function.comp_apply,
        map_mul, AlgHom.comp_apply] using congrArg κ (congrFun hu j)
  obtain ⟨τ, hτ⟩ := h_conj (κ.comp v₀) (κ.comp v₁) (κ u) h_κ
  have h_eq_κ (l : G × ι) : κ (v₁ (b l.fst l.snd)) = κ (u * v₀ (b (τ * l.fst) l.snd)) := by
    simpa only [Function.comp_apply, AlgHom.comp_apply, Pi.smul_apply, smul_eq_mul,
      map_mul] using congrFun (hτ l.fst) l.snd
  obtain ⟨a, ha, h_mul⟩ : ∃ a ∉ m, ∀ l : G × ι,
      a * v₁ (b l.fst l.snd) = a * (u * v₀ (b (τ * l.fst) l.snd)) :=
    h_near h_eq_κ
  refine ⟨a, ha, τ, fun C ψ h_unit ρ ↦ ?_⟩
  -- after inverting `a` the coordinate vectors are proportional, so the points of `Y` agree
  have h_coord : ψ ∘ v₁ ∘ b ρ = u.map ψ.hom.toMonoidHom • ψ ∘ v₀ ∘ b (τ * ρ) := by
    funext l
    have h_l : ψ a * ψ (v₁ (b ρ l)) = ψ a * (ψ u * ψ (v₀ (b (τ * ρ) l))) := by
      simpa only [map_mul] using congrArg ψ (h_mul (ρ, l))
    exact h_unit.mul_left_cancel h_l
  refine ((hy₀ (τ * ρ)).map_unit_smul ψ (u.map ψ.hom.toMonoidHom)).ext ?_
  rw [← h_coord]
  exact (hy₁ ρ).comp ψ

/-- Let `ν ≫ α = n • l` for maps `α : N' ⟶ N`, `ν : Q ⟶ N'` and `l : Q ⟶ N` of abelian functors,
where `n ≠ 0` and `l` is an equivalence for a coefficient functor `F` (`IsCohomEquiv`: each
`H.map F l m`, pull-back on the cohomology `H^m(·, F)`, is bijective) on which the field `k` of
characteristic zero acts. Then pull-back along `α` is injective on `H^m(·, F)`. -/
lemma New.Variety.injective_H_map_of_comp_eq_nsmul {C : Type 1} [Category C] (k : Type) [Field k]
    [CharZero k] {F : AbFunctor C} [CoeffAction k F] {N N' Q : AbFunctor C} {α : N' ⟶ N}
    {ν : Q ⟶ N'} {l : Q ⟶ N} {n : ℕ} (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (h_l : IsCohomEquiv F l) (m : ℕ) :
    Injective (H.map F α m) := by
  -- `H(ν) ∘ H(α) = n • H(l)`, and multiplication by `n` is injective on a vector space over `k`.
  have h_fun : H.map F ν m ∘ H.map F α m = fun x ↦ n • H.map F l m x := by
    funext x
    rw [Function.comp_apply, ← H.map_comp]
    have h_hom : H.mapHom F Q N m (ν ≫ α) = n • H.mapHom F Q N m l := by rw [h_comp, map_nsmul]
    exact DFunLike.congr_fun h_hom x
  have h_torsionFree : HasUniqueDiv (H Q F m) := .of_isTorsionFree k (H Q F m)
  refine Injective.of_comp (f := H.map F ν m) ?_
  rw [h_fun]
  exact (nsmul_right_injective hn).comp (h_l m).injective

/-- Each point of `galoisCover L f b` over `A` yields, for every `σ : G`, a point of `O A` lying
over `projSpace.mk (x.val.snd ∘ f ∘ X) x.property.right`. -/
private lemma New.Variety.CutsOutLocus.mem_subfunctor_of_galoisCover {k ι F G : Type} [Field k]
    [Field F] {R : CommRingCat}
    [Algebra R.carrier k] [Algebra k F] {g : ι → CommAlgCat.of k F} {d : ℕ}
    {Y : Over (AlgebraicGeometry.Spec R)} {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)}
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {B : CommAlg k}
    {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B}
    {b : G → ι → B} (hb_hom : ∀ σ : G, IsHomogeneousSolution k g (b σ))
    (hb_forms : ∀ σ : G, evalForms Λ (b σ) = f ∘ X)
    {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d)} {O : Subfunctor Γ.toFunctor}
    (hO :
      ∀ {A : CommAlg k} {x : PointsIn Y A} {v : ι → A} {hv : span (Set.range (evalForms Λ v)) = ⊤},
        IsHomogeneousSolution k g v → IsCoordsWithUnit L x v →
          ∃ hΓ : (x, projSpace.mk (evalForms Λ v) hv) ∈ Γ.obj A,
        ⟨(x, projSpace.mk (evalForms Λ v) hv), hΓ⟩ ∈ O A)
    {A : CommAlg k} (x : (galoisCover L f b).obj A) (σ : G) :
    ∃ hΓ, ⟨(x.val.fst σ, projSpace.mk _ x.property.right), hΓ⟩ ∈ O A := by
  have h_vec : evalForms Λ (x.val.snd ∘ b σ) = x.val.snd ∘ f ∘ X := by
    rw [evalForms_map, hb_forms σ]
  have hv : span (Set.range (evalForms Λ (x.val.snd ∘ b σ))) = ⊤ := h_vec.symm ▸ x.property.right
  have h_pt :
      projSpace.mk (evalForms Λ (x.val.snd ∘ b σ)) hv =
        projSpace.mk (x.val.snd ∘ f ∘ X) x.property.right := by
    simp only [h_vec]
  exact h_pt ▸ hO (hv := hv) ((hb_hom σ).map x.val.snd) (x.property.left σ)

/-- Near any prime `m` of a test `k`-algebra `A`, every point `x` of `projSpace k d` lifts locally
to `galoisCover L f b`. -/
private lemma New.Variety.CutsOutLocus.exists_galoisCover_lift_near_prime {k ι F G : Type}
    [Field k] [Field F] [Fintype G]
    {R : CommRingCat} [Algebra R.carrier k] [Finite ι] [Algebra k F] {g : ι → CommAlgCat.of k F}
    {d : ℕ} {Y : Over (AlgebraicGeometry.Spec R)}
    {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)} {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (CommAlgCat.of k F)}
    (hξ : IsCoordsWithUnit L ξ g) {B : CommAlg k} {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B}
    {b : G → ι → B} (hb_hom : ∀ σ : G, IsHomogeneousSolution k g (b σ))
    (hb_forms : ∀ σ : G, evalForms Λ (b σ) = f ∘ X) (h_fin : f.toRingHom.Finite)
    (h_inj : Function.Injective f) {A : CommAlg k} (hA : IsTest A) (m : Ideal A) [m.IsPrime]
    (x : (projSpace k d).obj A) :
    ∃ a ∉ m, ∀ (C : CommAlg k) (ψ : A ⟶ C), IsUnit (ψ a) →
      ∃ y : (galoisCover L f b).obj C,
        projSpace.mk (y.val.snd ∘ f ∘ X) y.property.right = (projSpace k d).map ψ x := by
  obtain ⟨⟨w⟩, hw : span (.range w) = ⊤⟩ := x
  obtain ⟨a, ha, h_cover⟩ :=
    exists_cover_point_near_prime hξ hb_hom hb_forms h_fin h_inj hA m hw
  refine ⟨a, ha, fun C ψ h_unit ↦ ?_⟩
  obtain ⟨y, v', hy, hv'⟩ := h_cover C ψ h_unit
  have h_span_w : span (Set.range (ψ ∘ w)) = ⊤ := unimodular.map ψ (a := ⟨w⟩) hw
  have h_span : span (Set.range (v' ∘ f ∘ X)) = ⊤ := by rwa [hv']
  have h_pt : projSpace.mk (v' ∘ f ∘ X) h_span = projSpace.mk (ψ ∘ w) h_span_w := by
    simp only [hv']
  exact ⟨⟨(y, v'), hy, h_span⟩, h_pt⟩

/-- `genericOver` satisfies Zariski descent for `genericCoeff` on `PadicTest`. -/
private lemma New.Variety.CutsOutLocus.hasZariskiDescent_genericOver_id {p : ℕ} {k : Type}
    [Field k] [EmbeddedInQpBar p k] :
    HasZariskiDescent (𝟭 PadicTest ⋙ genericOver (p := p) (k := k) ⋙
      forget₂ (CommAlg k) CommRingCat) genericCoeff := by
  obtain ⟨e, -⟩ := exists_periodAlg_iso_genericAlg (p := p)
  exact hasZariskiDescent_genericOver (k := k) (𝟭 _) (hasPartitions_periodAlg _ e)

/-- Pull-back along a Noether normalisation is injective on cohomology. Let `Y` be embedded in
projective space by `L`, `ξ` a point of `Y` over a field with coordinates `g`, and `Λ` a Noether
normalisation of `g`. Let `O ⊆ Γ ⊆ Y × ℙ^d` contain `(x, [Λ(v)])` for every coordinate vector `v` of
`x` solving the homogeneous equations of `g` (`hO`). Then pull-back along `O → ℙ^d` is injective on
`H^n` on `p`-adic tests with coefficients `genericCoeff` (a test with ring R ↦ R[1/p]), taking the
free abelian groups on points with values in `genericOver` (R ↦ R[1/p] as a `k`-algebra).

The proof follows [Suslin and Voevodsky, *Singular homology of abstract algebraic varieties*
(§5, transfer map Tr_{X/S}, p. 70)][suslin-voevodsky1996]. -/
lemma New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective {p : ℕ} {k ι F : Type}
    [Field k] [EmbeddedInQpBar p k] [Field F] {R : CommRingCat} [Algebra R.carrier k] [Finite ι]
    [Algebra k F] {g : ι → CommAlgCat.of k F} {d n : ℕ} {Y : Over (AlgebraicGeometry.Spec R)}
    {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)} {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (CommAlgCat.of k F)}
    (hξ : IsCoordsWithUnit L ξ g) (hΛ : IsNoetherNormalization (k := k) Λ g)
    {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d)} {O : Subfunctor Γ.toFunctor}
    (hO :
      ∀ {A : CommAlg k} {x : PointsIn Y A} {v : ι → A} {hv : span (Set.range (evalForms Λ v)) = ⊤},
        IsHomogeneousSolution k g v → IsCoordsWithUnit L x v →
          ∃ hΓ : (x, projSpace.mk (evalForms Λ v) hv) ∈ Γ.obj A,
        ⟨(x, projSpace.mk (evalForms Λ v) hv), hΓ⟩ ∈ O A) :
    Function.Injective
      (H.map genericCoeff (genericOver.whiskerLeft
        (freeAb.map (O.ι ≫ Γ.ι ≫ snd (algPointsOf k R Y) (projSpace k d)))) n) := by
  -- Points of `W`, the Galois cover of the cone of `g`, map to `O` once for each `σ ∈ G`, over
  -- one point of `ℙ^d`; `f`, `b` and `h_conj` come from the Galois hull.
  obtain ⟨G, B, _, f, b, hb, h_fin, h_inj, h_conj⟩ := hΛ.exists_galois_closure
  obtain ⟨hb_hom, hb_forms⟩ := forall_and.mp hb
  let T : PadicTest ⥤ CommAlg k := genericOver (p := p)
  let W : PadicTest ⥤ Type 1 := T ⋙ galoisCover L f b
  let t (σ : G) : W ⟶ T ⋙ O.toFunctor :=
    { app c := ↾fun x ↦ ⟨_, (mem_subfunctor_of_galoisCover hb_hom hb_forms hO x σ).snd⟩
      naturality c₁ c₂ φ := rfl }
  let π : T ⋙ O.toFunctor ⟶ T ⋙ projSpace k d :=
    T.whiskerLeft (O.ι ≫ Γ.ι ≫ snd (algPointsOf k R Y) (projSpace k d))
  have h_over (σ : G) : t σ ≫ π = t 1 ≫ π := rfl
  -- The transfer gives `ν ≫ ℤ[π] = card G • l`; by `h_eqv`, `l` is an equivalence once the image
  -- of `W` is dense in `ℙ^d` and the pairs with permuted tuples `(t σ)_σ` are dense in `W ×_ℙ W`.
  obtain ⟨Q, -, l, ν, -, -, h_transfer, h_eqv⟩ := exists_transfer_map h_over
  have h_test (c : PadicTest) : IsTest (T.obj c) := c.isTest.localization
  -- by Zariski descent, density may be checked near each maximal ideal of a test ring
  have h_zar := hasZariskiDescent_genericOver_id (p := p) (k := k)
  suffices h_l : IsCohomEquiv genericCoeff l by
    exact injective_H_map_of_comp_eq_nsmul k Fintype.card_ne_zero h_transfer h_l n
  refine h_eqv _ (h_zar fun c x (m : Ideal (T.obj c)) hm ↦ ?_)
    (h_zar fun c x (m : Ideal (T.obj c)) hm ↦ ?_)
  · -- near `m`, a point `[w]` of projective space comes from `W`
    obtain ⟨a, ha, h_lift⟩ :=
      exists_galoisCover_lift_near_prime hξ hb_hom hb_forms h_fin h_inj (h_test c) m x
    exact ⟨a, ha, fun c' φ h_unit ↦ h_lift _ (T.map φ) h_unit⟩
  · -- near `m`, two points of `W` over one point of projective space differ by some `τ : G`
    let x₀ : W.obj c := x.val 0
    let x₁ : W.obj c := x.val 1
    obtain ⟨u, hu⟩ : ∃ u : (T.obj c)ˣ, u • x₀.val.snd ∘ f ∘ X = x₁.val.snd ∘ f ∘ X :=
      projSpace.mk_eq_mk_iff_exists_unit.mp (x.property 0 1)
    obtain ⟨a, ha, τ, h_shift⟩ :=
      exists_map_mul_eq_map_near_prime h_conj (h_test c) m x₀.property.left x₁.property.left hu
    refine ⟨a, ha, fun c' φ h_unit ↦ ⟨.mulLeft τ, fun ρ ↦ ?_⟩⟩
    -- the two points lie over one point of projective space
    have h_base : (t 1 ≫ π).app c' (((cech (t 1 ≫ π) 1).map φ x).val 1) =
        (t 1 ≫ π).app c' (((cech (t 1 ≫ π) 1).map φ x).val 0) :=
      ((cech (t 1 ≫ π) 1).map φ x).property 1 0
    have h_eq : (x₀.val.fst (τ * ρ)).map (T.map φ) = (x₁.val.fst ρ).map (T.map φ) :=
      h_shift _ (T.map φ) h_unit ρ
    -- a point of `O` is determined by its point of `Y` and its point of projective space
    exact Subtype.ext (Subtype.ext (Prod.ext h_eq.symm h_base))

end NormalizationPullback

end
