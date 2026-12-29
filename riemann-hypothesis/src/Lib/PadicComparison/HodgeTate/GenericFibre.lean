module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import Lib.General.Algebra.CohomologyBaseChange
import Lib.Cohomology.Etale.DenseSubfunctors
import Lib.PadicComparison.Completion
public import Lib.PadicComparison.Descent.TestCovers -- shake: keep (needed public by an exposed definition)
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import Lib.PadicHodge.PeriodRings.CrystallineRings
import TauCeti.RingTheory.Etale.Lifting

/-!
# The ring R[1/p] of a p-adic test and the square-zero extension W(R♭)[1/p]/(ker θ)²

Let `c` be a p-adic test with ring R = `c.ProdRing`, a product of valuation rings over O_C. Put K =
R[1/p] (`New.Variety.PadicTest.GenericRing`) and B = W(R♭)[1/p]/(ker θ)², where θ is Fontaine's map.
Since p is not a zero divisor in R, the map R → K is injective. B is a square-zero extension of K by
K, and the map ℚ̄_p → K lifts uniquely to B over ℤ_p. Both constructions are functorial in `c`.

## Main definitions and results

* `New.Variety.genericOver`, `New.Variety.thickeningOver`: `c ↦ K` and `c ↦ B` as functors to
  `k`-algebras.
* `New.Variety.thickeningOver.exact_mulMu_proj`: `0 → K → B → K → 0` is exact; the first map comes
  from multiplication by `μ` (`New.Period.mu`).
* `New.Variety.exists_periodAlg_iso_genericAlg`, `New.Variety.hasZariskiDescent_genericOver`: `K` as
  a completed tensor product; Zariski descent.

Notions from other files:
* `New.Variety.PadicTest.TiltRing`: The tilt R♭, the inverse limit of R/p along Frobenius.
* `New.Period.Ainf`: The ring A_inf of p-typical Witt vectors over the tilt O♭ of O_C.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

@[expose] public section

noncomputable section

/-! ## The ring R[1/p] and injectivity of R → R[1/p] -/

namespace New.Variety.PadicTest

variable {p : ℕ} [ThePrime p] (c : PadicTest)

/-- The ring R[1/p] obtained by inverting p in the ring R of a p-adic test. -/
abbrev GenericRing : Type := Localization.Away (p : c.ProdRing)

/-- The map `R → R[1/p]` is injective: an element of the ring `R` of a p-adic test that becomes
zero in `R[1/p]` is zero, since `p` is not a zero divisor in `R`. -/
lemma eq_zero_of_algebraMap_genericRing (x : c.ProdRing)
    (hx : algebraMap c.ProdRing c.GenericRing x = 0) :
    x = 0 :=
  -- `p` is regular in `c.ProdRing`, so inverting `p` is injective.
  (IsLocalization.Away.injective_iff_isRegular (S := c.GenericRing) (p : c.ProdRing)).mpr
    (isLeftRegular_iff_isRegular.mp c.isLeftRegular_p) (hx.trans (map_zero _).symm)

end New.Variety.PadicTest

/-! ## The square-zero extension W(R♭)[1/p]/(ker θ)² of R[1/p] -/

section GenericFibreTests

namespace New.Variety

open CategoryTheory Function Ideal WittVector Period Algebra IsLocalization RingHom PadicTest
  Functor CommAlgCat Quot FormallySmooth FormallyUnramified

/-- The field k has characteristic zero and comes with an embedding in Q̄_p, the algebraic
closure of ℚ_p, for the fixed prime p. -/
class EmbeddedInQpBar (p : outParam ℕ) (k : outParam Type) [Field k] extends ThePrime p,
  Algebra k (PadicAlgCl p), CharZero k

section

variable {p : ℕ} [ThePrime p] (c : PadicTest)

namespace PadicTest

/-- The ℂ_p-algebra structure on R[1/p] of a p-adic test with ring R, induced from its structure map
O_C → R by inverting p. It is introduced through a choice, so that its definition does not
unfold. -/
instance algebraGenericRing : ∀ c : PadicTest, Algebra ℂ_[p] c.GenericRing :=
  (@exists_eq _ (map _ ·.structureMap (powers_le_comap_powers p _) |>.toAlgebra)).choose

/-- For a p-adic test c with ring R, the structure map ℂ_p → K = R[1/p]. -/
def genericStructureMap : ℂ_[p] →+* c.GenericRing := algebraMap ℂ_[p] c.GenericRing

/-- On `O_C`, the structure map `ℂ_p → R[1/p]` is the structure map `O_C → R` of the test followed
by `R → R[1/p]`. -/
lemma genericStructureMap_coe (x : OC) :
    c.genericStructureMap x.val = algebraMap ((i : c.Index) → c.Cell i) c.GenericRing
      (c.structureMap x) := by
  -- The algebra structure is defined through a choice, so the proof opens that choice.
  simpa +instances [genericStructureMap, algebraGenericRing] using! map_eq ..

/-- `O_C → ℂ_p → R[1/p]` is a scalar tower: on `O_C`, `genericStructureMap` is the structure map
`O_C → R` followed by `R → R[1/p]` (`genericStructureMap_coe`). -/
instance : IsScalarTower OC ℂ_[p] c.GenericRing :=
  .of_algebraMap_eq fun x ↦ (c.genericStructureMap_coe x).symm

/-- For a p-adic test with ring R, the map W(R^♭)[1/p] → R[1/p] obtained from Fontaine's map θ:
W(R^♭) → R by inverting p. -/
def thetaGeneric : Localization.Away (p : WittVector p c.TiltRing) →+* c.GenericRing :=
  IsLocalization.map c.GenericRing (fontaineTheta c.ProdRing p)
    (powers_le_comap_powers p (fontaineTheta c.ProdRing p))

/-- On `A_inf`, the map `θ : W(R♭)[1/p] → R[1/p]` is Fontaine's `θ : A_inf → O_C` followed by the
structure map. -/
lemma thetaGeneric_algebraMap_ainf (a : Ainf) :
    c.thetaGeneric (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) a) =
      c.genericStructureMap (theta a) := by
  -- On `A_inf` the algebra map to `W(R♭)` is induced by the tilt of `O_C → R`, by definition.
  change c.thetaGeneric (algebraMap (WittVector p c.TiltRing) _
    (WittVector.map (PreTilt.map p c.structureMap) a)) = _
  rw [thetaGeneric, IsLocalization.map_eq, WittVector.theta_natural, genericStructureMap_coe]

/-- `θ` kills the element `μ = [ε] - 1` of `A_inf`. -/
lemma thetaGeneric_mu :
    c.thetaGeneric (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) mu) = 0 := by
  simp [thetaGeneric_algebraMap_ainf, mu_eq]

/-- For a p-adic test with ring R, the quotient B = W(R^♭)[1/p]/(ker θ)², where
θ: W(R^♭)[1/p] → R[1/p]. -/
abbrev Thickening : Type := Localization.Away (p : WittVector p c.TiltRing) ⧸ ker c.thetaGeneric ^ 2

/-- For a p-adic test with ring R, the ring map W(R^♭)[1/p]/(ker θ)² → R[1/p] induced by θ. -/
def thickeningProj :
    Localization.Away (p : WittVector p c.TiltRing) ⧸ ker c.thetaGeneric ^ 2 →+* c.GenericRing :=
  Ideal.Quotient.lift (ker c.thetaGeneric ^ 2) c.thetaGeneric (pow_le_self (by simp))

/-- `R[1/p]` is the localisation of `R` at the image under `f : S → R` of the powers of `p`, for any
ring `S`. -/
instance isLocalization_genericRing {S : Type*} [CommRing S] (f : S →+* c.ProdRing) :
    IsLocalization (Submonoid.map f (Submonoid.powers (p : S))) c.GenericRing := by
  rw [Submonoid.map_powers, map_natCast]
  infer_instance

/-- The map `W(R♭)[1/p] / (ker θ)² → R[1/p]` induced by `θ` is onto: Fontaine's `θ` is onto, and it
stays onto after inverting `p`. -/
lemma thickeningProj_surjective : Surjective c.thickeningProj :=
  (surjective_lift _).2 (map_surjective_of_surjective
    (M := Submonoid.powers (p : WittVector p c.TiltRing)) (Q := c.GenericRing)
    (S := Localization.Away (p : WittVector p c.TiltRing))
    fontaineTheta_surjective_of_isAbsIntegrallyClosed)

/-- The kernel of `θ : W(R♭)[1/p] → R[1/p]` is generated by the image of `ξ`: Fontaine's `θ` has
kernel `(ξ)`, and inverting `p` keeps this. -/
lemma ker_thetaGeneric_eq_span_xi :
    ker c.thetaGeneric =
      span {algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi} := by
  -- The image of `ξ` in `W(R♭)[1/p]` passes through `W(R♭)`, by the definition of the algebra.
  change _ = span {(algebraMap (WittVector p c.TiltRing) _
    (WittVector.map (algebraMap OFlat c.TiltRing) xi))}
  simp [thetaGeneric, ker_map, map_span]

lemma thickeningProj_surjective_and_ker_thetaGeneric :
    Surjective c.thickeningProj ∧
      ker c.thetaGeneric =
        span {algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi} :=
  ⟨c.thickeningProj_surjective, c.ker_thetaGeneric_eq_span_xi⟩

lemma ker_thickeningProj_sq : ker c.thickeningProj ^ 2 = ⊥ := by
  simp [thickeningProj, ker_quotient_lift, ← Ideal.map_pow]

/-- The product of two elements in the kernel of the thickening projection is zero. -/
lemma mul_eq_zero_of_mem_ker_thickeningProj {a b : c.Thickening}
    (ha : a ∈ ker c.thickeningProj) (hb : b ∈ ker c.thickeningProj) : a * b = 0 := by
  have h_sq : ker c.thickeningProj * ker c.thickeningProj = ⊥ :=
    (pow_two (ker c.thickeningProj)).symm.trans c.ker_thickeningProj_sq
  exact h_sq.le (mul_mem_mul ha hb)

/-- The projection of the thickening respects the action of the p-adic integers. -/
lemma thickeningProj_padicInt (a : ℤ_[p]) :
    c.thickeningProj (algebraMap ℤ_[p] c.Thickening a) =
      c.genericStructureMap (algebraMap ℤ_[p] (PadicAlgCl p) a) := by
  -- There is only one ring map `ℤ_p → OC`.
  rw [IsScalarTower.algebraMap_apply ℤ_[p] Ainf c.Thickening]
  exact (c.thetaGeneric_algebraMap_ainf _).trans
    (congrArg c.genericStructureMap ((OC.toPadicIntAlgHom _).commutes a))

/-- The structure map `ℚ̄_p → ℂ_p → R[1/p]` lifts uniquely along `thickeningProj` to a
`ℤ_p`-algebra map into the thickening, since `ℚ̄_p` is formally étale over `ℤ_p`. -/
lemma existsUnique_lift_thickening :
    ∃! ρ : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening,
      ∀ z : PadicAlgCl p, c.thickeningProj (ρ z) = c.genericStructureMap z := by
  -- `thickeningProj` is onto with square-zero kernel, and `ℤ_p → ℚ_p → ℚ̄_p` is formally étale.
  let : Algebra ℤ_[p] c.GenericRing := restrictScalars ℤ_[p] ℂ_[p] c.GenericRing
  have h_nil : IsNilpotent (ker c.thickeningProj) := ⟨2, c.ker_thickeningProj_sq⟩
  have : FormallyEtale ℤ_[p] ℚ_[p] := .of_isLocalization (nonZeroDivisors ℤ_[p])
  have : FormallyEtale ℚ_[p] (PadicAlgCl p) := .of_isSeparable ℚ_[p] (PadicAlgCl p)
  have : FormallyEtale ℤ_[p] (PadicAlgCl p) := .comp ℤ_[p] ℚ_[p] (PadicAlgCl p)
  -- The structure map `ℚ̄_p → ℂ_p → R[1/p]` as a `ℤ_p`-algebra map.
  let s : PadicAlgCl p →ₐ[ℤ_[p]] c.GenericRing :=
    { toRingHom := c.genericStructureMap.comp (algebraMap (PadicAlgCl p) ℂ_[p])
      commutes' := fun _ ↦ rfl }
  let π : c.Thickening →ₐ[ℤ_[p]] c.GenericRing := { toRingHom := c.thickeningProj
                                                    commutes' := c.thickeningProj_padicInt }
  change ∃! ρ : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening, ∀ z, π (ρ z) = s z
  simpa only [AlgHom.ext_iff, AlgHom.comp_apply] using
    FormallyEtale.existsUnique_lift_of_surjective π c.thickeningProj_surjective h_nil s

/-- The unique `ℤ_p`-algebra map from `ℚ̄_p` to the thickening that lifts the structure map
`ℚ̄_p → ℂ_p → R[1/p]` along `thickeningProj`. -/
def uniqueLift : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening :=
  c.existsUnique_lift_thickening.exists.choose

lemma thickeningProj_uniqueLift (z : PadicAlgCl p) :
    c.thickeningProj (c.uniqueLift z) = c.genericStructureMap z :=
  c.existsUnique_lift_thickening.exists.choose_spec z

/-- Every `ℤ_p`-algebra map that lifts the structure map along `thickeningProj` is
`uniqueLift`. -/
lemma eq_uniqueLift (ρ : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening)
    (hρ : ∀ z : PadicAlgCl p, c.thickeningProj (ρ z) = c.genericStructureMap z) :
      ρ = c.uniqueLift :=
  c.existsUnique_lift_thickening.unique hρ c.thickeningProj_uniqueLift

variable {c} {d : PadicTest} (f : c ⟶ d)

/-! ### Maps induced by a morphism of tests -/

/-- For a morphism of p-adic tests with rings R, R', the induced ℂ_p-algebra map
R[1/p] → R'[1/p]. -/
def mapGeneric : c.GenericRing →ₐ[ℂ_[p]] d.GenericRing where
  toRingHom := IsLocalization.map d.GenericRing f.toRingHom (powers_le_comap_powers p f.toRingHom)
  commutes' _ := by
    simp +instances [algebraMap_toAlgebra, algebraGenericRing, IsLocalization.map_map]
    congr
    exact f.comp_algebraMap

/-- `mapGeneric f` extends the map `f : R → R'` of the rings of the tests. -/
lemma mapGeneric_algebraMap (x : c.ProdRing) :
    mapGeneric f (algebraMap c.ProdRing c.GenericRing x) =
      algebraMap d.ProdRing d.GenericRing (f.toRingHom x) :=
  lift_eq ..

/-- For a morphism of p-adic tests, the induced A_inf-algebra map between the quotients
W(R^♭)[1/p]/(ker θ)². -/
def mapThickening : c.Thickening →ₐ[Ainf] d.Thickening :=
  quotientMapₐ (ker d.thetaGeneric ^ 2)
    -- the map of Witt vectors induced by `f`, with `p` inverted
    { toRingHom := IsLocalization.map _ (_ : WittVector p c.TiltRing →+* WittVector p d.TiltRing)
        (powers_le_comap_powers p _), commutes' :=
      fun a ↦ (map_eq ..).trans (congrArg _ (((tilt ⋙ wittFunctor).map f).hom'.commutes' a)) }
    -- both kernels are generated by the image of `xi`
    (by
      simp [thickeningProj_surjective_and_ker_thetaGeneric, span_singleton_pow, -AlgHom.coe_mk]
      exact subset_span (congrArg (· ^ 2) ((map_eq ..).trans
        (congrArg _ (((tilt ⋙ wittFunctor).map f).hom'.commutes' xi)))))

/-- The maps induced by `f` on the thickenings and on the rings `R[1/p]` commute with the
projections `thickeningProj`. -/
lemma thickeningProj_mapThickening :
    ∀ x : c.Thickening,
      d.thickeningProj (mapThickening f x) = mapGeneric f (c.thickeningProj x) := by
  rintro ⟨x⟩
  change d.thetaGeneric _ = mapGeneric f (c.thetaGeneric x)
  simp [thetaGeneric, mapGeneric, IsLocalization.map_map, RingHom.comp, WittVector.theta_natural,
    tilt, wittFunctor]

/-- Functoriality of the `ℤ_p`-algebra lift `uniqueLift` from `ℚ̄_p` to `B = W(R♭)[1/p]/(ker θ)²`,
proved by uniqueness of lifts of `d.genericStructureMap`. -/
lemma mapThickening_uniqueLift (z : PadicAlgCl p) :
    mapThickening f (c.uniqueLift z) = d.uniqueLift z := by
  -- `mapThickening f` composed with the lift for `c` lifts `d.genericStructureMap`; such a lift is
  -- unique.
  have h_lift (w : PadicAlgCl p) :
      d.thickeningProj (mapThickening f (c.uniqueLift w)) = d.genericStructureMap w := by
    rw [thickeningProj_mapThickening, thickeningProj_uniqueLift]
    exact (mapGeneric f).commutes _
  exact DFunLike.congr_fun
    (d.eq_uniqueLift (((mapThickening f).restrictScalars ℤ_[p]).comp c.uniqueLift) h_lift) z

/-! ### The functors `c ↦ c.GenericRing` and `c ↦ c.Thickening` -/

/-- The functor sending a p-adic test with ring R to R[1/p], as a ℂ_p-algebra. -/
def genericAlg : PadicTest ⥤ CommAlg ℂ_[p] where
  obj c := CommAlgCat.of ℂ_[p] c.GenericRing
  map f := ofHom (mapGeneric f)
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext IsLocalization.map_id)
  map_comp := by aesop (add simp [mapGeneric, IsLocalization.map_map])

/-- The functor from p-adic tests to test rings (`TestRing`: commutative rings with the test
property, which passes from R to R[1/p]) sending a test with ring R to R[1/p]. -/
def genericTest : PadicTest ⥤ TestRing :=
  -- The maps are written out, so that the kernel compares a test with its twists without
  -- unfolding `genericAlg`.
  ObjectProperty.lift _
    { genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) CommRingCat with
      obj := _,
      map f := CommRingCat.ofHom (mapGeneric f).toRingHom }
    fun c ↦ c.isTest.localization

end PadicTest

/-- The coefficient on p-adic tests sending a test with ring R to the additive group of R[1/p]. -/
abbrev genericCoeff : AbFunctor PadicTest := moduleCoeff (asModules genericAlg)

/-! ### Comparison with completed tensor products, and Zariski descent -/

/-- On p-adic tests with ring R there is a natural isomorphism of ℂ_p-modules (bound as `θ` in the
statement) from ℂ_p ⊗_{O_C} (O_C ⊗_{A_inf} W(R^♭))^, the hat denoting p-adic completion, to R[1/p],
sending a ⊗ (1 ⊗ w) to a · (Fontaine's map `fontaineTheta` applied to w). -/
lemma exists_periodAlg_iso_genericAlg :
    ∃ θ : asModules (tilt ⋙ periodAlg OC) ⋙ tensorWith ℂ_[p] ℂ_[p] ≅ asModules genericAlg,
      ∀ (c : PadicTest) (a : ℂ_[p]) (w : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)),
        θ.hom c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w)) =
          c.genericStructureMap a * algebraMap c.ProdRing c.GenericRing
            (fontaineTheta c.ProdRing p w) := by
  -- Compose three isomorphisms: `thetaIso : O_C ⊗ W(ProdRing♭) ≅ ProdRing` under completion, the
  -- inverse of `ProdRing ≅ ProdRing^`, and `ℂ_p ⊗ ProdRing ≅ ProdRing[1/p]`.
  let toCpl : algFunctor ≅ algFunctor ⋙ algCompletion OC p :=
    isoOfAppBijective (algFunctor.whiskerLeft (algCompletion.of OC p)) fun c ↦
      AdicCompletion.of_bijective_iff.mpr (IsAdicComplete.pi_span_natCast p)
  let θ : tilt ⋙ periodAlg OC ≅ algFunctor :=
    isoWhiskerRight thetaIso (algCompletion OC p) ≪≫ toCpl.symm
  have hθ (c : PadicTest) (w : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)) :
      θ.hom c (.of _ _ (1 ⊗ₜ w)) = fontaineTheta c.ProdRing p w := by
    rw [← c.thetaIso_hom_one_tmul w]
    exact (congrArg _ (adicMap_algebraMap ..)).trans (toCpl.hom_inv_id_app_apply ..)
  let invert : asModules algFunctor ⋙ tensorWith ℂ_[p] ℂ_[p] ≅ asModules genericAlg :=
    NatIso.ofComponents
      (fun c ↦
        ((isLocalization_iff_isPushout _ ℂ_[p]).1
          (c.isLocalization_genericRing _)).symm.out.equiv.toModuleIso)
      fun f ↦ ModuleCat.hom_ext <| tmul_ext fun a x ↦ by
        -- Both sides unfold to `a • algebraMap _ _ (f x)`, through the composite module maps and
        -- the pushout equivalence.
        exact .symm ((map_smul (mapGeneric f) a _).trans
          (congrArg (a • ·) (mapGeneric_algebraMap f x)))
  refine ⟨isoWhiskerRight θ (asModules (𝟭 _) ⋙ tensorWith ℂ_[p] ℂ_[p]) ≪≫ invert, fun c a w ↦ ?_⟩
  -- `invert` sends `a ⊗ x` to `a • x`, and `θ` sends `1 ⊗ w` to `θ(w)`.
  exact (congrArg (a • algebraMap c.ProdRing c.GenericRing ·) (hθ c w)).trans
    (c.algebraGenericRing.smul_def' a _)

end

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

/-- `ℂ_p` is a `k`-algebra through `k → ℚ̄_p → ℂ_p`. -/
instance : Algebra k ℂ_[p] := .restrictScalars k (PadicAlgCl p) _

/-- `k` acts on `R[1/p]` through `k → ℂ_p`. -/
instance : CoeffAction k genericCoeff := ⟨CoeffAction.act.comp (algebraMap k ℂ_[p])⟩

/-- For a field k with an embedding in Q̄_p, the functor sending a p-adic test with ring R to
R[1/p], as a k-algebra. -/
def genericOver : PadicTest ⥤ CommAlg k := genericAlg ⋙ restrictAlg k ℂ_[p]

/-- The thickening is a `k`-algebra through `k → ℚ̄_p` followed by `uniqueLift`. -/
instance : Algebra k c.Thickening :=
  (c.uniqueLift.toRingHom.comp (algebraMap k (PadicAlgCl p))).toAlgebra

/-- The functor sending a test `c` to the `k`-algebra `c.Thickening = W(R♭)[1/p] / (ker θ)²`. -/
def thickeningOver : PadicTest ⥤ CommAlg k where
  obj c := .of k c.Thickening
  map f := ofHom
    { toRingHom := mapThickening f
      commutes' := fun a ↦ mapThickening_uniqueLift f (algebraMap k (PadicAlgCl p) a) }
  map_id c := by
    ext ⟨x⟩
    exact congrArg (⟦·⟧) (by simpa using! IsLocalization.map_id x)
  map_comp f g := by
    ext ⟨x⟩
    exact congrArg (⟦·⟧) (by simpa using! .symm (IsLocalization.map_map ..))

/-- Let `Θ : C ⥤ PadicTest` and let `F : AbFunctor C`, a functor from `C` to abelian groups, be
additive on idempotent partitions (`CategoryTheory.HasPartitions`) for the rings `R` of the tests
`Θ(X)`. Then `F` satisfies Zariski descent (`New.Variety.HasZariskiDescent`) for the rings
`R[1/p]`. -/
lemma hasZariskiDescent_genericOver {C : Type 1} [Category C] (Θ : C ⥤ PadicTest) {F : AbFunctor C}
    (h : HasPartitions (Θ ⋙ ringFunctor) F) :
    HasZariskiDescent (Θ ⋙ genericOver ⋙ forget₂ (CommAlg k) CommRingCat) F := by
  -- The two hypotheses of `HasPartitions.hasZariskiDescent` for `R → R[1/p]`: the map is injective,
  -- and elements of `R[1/p]` are associated to elements of `R`, which are comparable for
  -- divisibility after cutting along an idempotent.
  exact h.hasZariskiDescent
    ⟨_, fun _ _ g ↦
      CommRingCat.hom_ext (RingHom.ext fun x ↦ (mapGeneric_algebraMap (Θ.map g) x).symm)⟩
    (fun c ↦ eq_zero_of_algebraMap_genericRing (Θ c))
    fun X ↦ (Θ.obj X).isTest.isComparableRing_of_associated exists_associated_localization

namespace thickeningOver

/-! ### The square-zero extension `0 → c.GenericRing → c.Thickening → c.GenericRing → 0` -/

/-- The projection `thickeningProj` from the thickening onto `R[1/p]`, as a natural map of
`k`-algebras. -/
def proj : thickeningOver (k := k) ⟶ genericOver where
  app c := CommAlg.homOfRingHom c.thickeningProj fun a ↦
    c.thickeningProj_uniqueLift (algebraMap k (PadicAlgCl p) a)
  naturality c d f := by
    ext x
    exact thickeningProj_mapThickening f x

/-- The additive map R[1/p] → W(R^♭)[1/p]/(ker θ)² sending θ(x) to the class of μx, where
μ = [ε] − 1. It is well defined since θ is onto and μ · ker θ ⊆ (ker θ)². -/
def mulMu : genericOver c →+ thickeningOver c :=
  c.thickeningProj.toAddMonoidHom.liftOfSurjective c.thickeningProj_surjective
    ⟨AddMonoidHom.mulLeft ⟦algebraMap Ainf _ mu⟧,
      fun _ hb ↦ c.mul_eq_zero_of_mem_ker_thickeningProj c.thetaGeneric_mu hb⟩

/-- `mulMu` sends `θ(b)` to `μ b`. -/
lemma mulMu_thickeningProj (b : c.Thickening) :
    mulMu c (c.thickeningProj b) = (algebraMap Ainf c.Thickening mu * b : c.Thickening) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- `proj` kills the image of `mulMu`, since `θ(μ) = 0`. -/
lemma proj_mulMu : ∀ t : genericOver.obj c, proj c (mulMu c t) = 0 := by
  refine c.thickeningProj_surjective.forall.mpr fun b ↦ ?_
  -- `proj c` is `thickeningProj`, and `θ(μ) = 0`.
  change c.thickeningProj (mulMu c (c.thickeningProj b)) = 0
  rw [mulMu_thickeningProj, map_mul,
    show c.thickeningProj (algebraMap Ainf c.Thickening mu) = 0 from c.thetaGeneric_mu, zero_mul]

/-- `mulMu` is linear over the thickening, which acts on `R[1/p]` through `proj`. -/
lemma mulMu_proj_mul (b : thickeningOver.obj c) :
    ∀ t : genericOver.obj c, mulMu c (proj c b * t) = b * mulMu c t := by
  refine c.thickeningProj_surjective.forall.mpr fun b' ↦ ?_
  -- `b` lives in `thickeningOver.obj c`, and `proj c b` is `c.thickeningProj b` up to unfolding.
  refine (congrArg (mulMu c) (map_mul c.thickeningProj b b').symm).trans <|
    (mulMu_thickeningProj ..).trans ?_
  rw [mulMu_thickeningProj]
  exact mul_left_comm ..

/-- `mulMu` commutes with the maps induced by a morphism `f` of tests. -/
lemma map_mulMu (d : PadicTest) (f : c ⟶ d) :
    ∀ t : genericOver.obj c, thickeningOver.map f (mulMu c t) = mulMu d (genericOver.map f t) := by
  refine c.thickeningProj_surjective.forall.mpr fun b ↦ ?_
  change mapThickening f (mulMu c (c.thickeningProj b)) =
    mulMu d (mapGeneric f (c.thickeningProj b))
  rw [← thickeningProj_mapThickening, mulMu_thickeningProj, mulMu_thickeningProj,
    map_mul (mapThickening f), AlgHom.commutes]

/-- `ξ` is not a zero divisor in `W(R♭)[1/p]`. -/
lemma isLeftRegular_xi {p : ℕ} [ThePrime p] (c : PadicTest) :
    IsLeftRegular (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi) := by
  -- The image of ξ generates the kernel of θ, so it is regular before inverting p.
  have := c.isIntegralPerfectoid_prodRing
  let ξ : WittVector p c.TiltRing := WittVector.map (PreTilt.map p c.structureMap) xi
  have hξ : ξ ∈ nonZeroDivisors (WittVector p c.TiltRing) :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span
      c.ker_theta
  have h_mem : algebraMap _ (Localization.Away (p : WittVector p c.TiltRing)) ξ ∈
      nonZeroDivisors (Localization.Away (p : WittVector p c.TiltRing)) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : WittVector p c.TiltRing))
      (Localization.Away _) hξ
  exact (isRegular_iff_mem_nonZeroDivisors.mpr h_mem).left

/-- For a `p`-adic test `c`, `mulMu c a` equals the class of `xi * y` in `c.Thickening` if and
only if `c.genericStructureMap (theta tau) * a = c.thetaGeneric y`. -/
private lemma mulMu_eq_mk_xi_mul_iff
    (y : Localization.Away (p : WittVector p c.TiltRing)) (a : c.GenericRing) :
    mulMu c a = Ideal.Quotient.mk (ker c.thetaGeneric ^ 2) (algebraMap Ainf _ xi * y) ↔
      c.genericStructureMap (theta tau) * a = c.thetaGeneric y := by
  obtain ⟨h_proj_surj, h_ker_eq⟩ := c.thickeningProj_surjective_and_ker_thetaGeneric
  obtain ⟨b, rfl⟩ := h_proj_surj a
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [mulMu_thickeningProj]
  change Ideal.Quotient.mk _ (algebraMap Ainf _ mu * x) = _ ↔
    c.genericStructureMap (theta tau) * c.thetaGeneric x = _
  rw [Ideal.Quotient.eq, ← thetaGeneric_algebraMap_ainf, ← map_mul,
    ← sub_mem_ker_iff, h_ker_eq, span_singleton_pow]
  simpa [← xi_mul_tau, mul_assoc, ← mul_sub, mem_span_singleton, sq, -isUnit_map_iff] using
    (isLeftRegular_xi c).dvd_cancel_left

/-- For a `p`-adic test `c` with ring `R`, `proj c : W(R♭)[1/p] / (ker θ)² → R[1/p]` is the map
induced by `θ`, and `mulMu c : R[1/p] → W(R♭)[1/p] / (ker θ)²` sends `θ(x)` to the class of `μx`,
where `μ = [ε] − 1`. The sequence `0 → R[1/p] → W(R♭)[1/p] / (ker θ)² → R[1/p] → 0` given by
`mulMu c` and `proj c` is exact: `proj c` is surjective, `mulMu c` is injective, and the image of
`mulMu c` is the kernel of `proj c`. -/
lemma exact_mulMu_proj :
    Surjective (proj c) ∧ Function.Injective (mulMu c) ∧ Exact (mulMu c) (proj c) := by
  -- `ker thetaGeneric = (ξ)` and `μ = ξ τ` with `t = θ(τ)` a unit of `c.GenericRing`; so `mulMu`
  -- is, up to the unit `t`, the isomorphism `c.GenericRing ≅ (ξ) / (ξ²)`.
  obtain ⟨h_proj_surj, h_ker_eq⟩ := c.thickeningProj_surjective_and_ker_thetaGeneric
  obtain ⟨t, ht⟩ : IsUnit (c.genericStructureMap (theta tau)) :=
    (IsUnit.mk0 ((theta tau : OC) : ℂ_[p]) (by simp)).map c.genericStructureMap
  refine ⟨h_proj_surj,
    by simpa [injective_iff_map_eq_zero', ← ht] using! mulMu_eq_mk_xi_mul_iff c 0, ?_⟩
  rintro ⟨x⟩
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ proj_mulMu c a⟩
  obtain ⟨y, rfl⟩ := mem_span_singleton.mp (h_ker_eq.le hx)
  exact ⟨_, (mulMu_eq_mk_xi_mul_iff c y _).mpr (by rw [← ht]; exact t.mul_inv_cancel_left _)⟩

/-- For a p-adic test with ring R, the multiplicative map x ↦ [x] from the tilt R^♭ to
B = W(R^♭)[1/p]/(ker θ)², the image of the Teichmüller lift. -/
def teichmullerLift : tilt c →* thickeningOver c :=
  (algebraMap (WittVector p c.TiltRing) c.Thickening).toMonoidHom.comp
    (@teichmuller p c.TiltRing ..)

end thickeningOver

end New.Variety

end GenericFibreTests

end
