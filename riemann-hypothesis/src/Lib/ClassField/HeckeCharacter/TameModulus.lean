module

public import Lib.SiegelWeil.SingularForms.CentreCoefficients
public import Lib.Weil.DualPair.KernelDecay
public import Lib.Weil.DualPair.KernelLaws
public import Lib.Adelic.Unitary.CongruenceLevels
import Lib.ClassField.HeckeCharacter.SplittingCharacters
import Lib.ClassField.Local.ArtinMap
import Lib.Cohomology.Etale.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Characters on determinants, local values and characters tame for a modulus

This file evaluates characters of U(1)(𝔸), the norm-one ideles of the CM field E, on determinants of
elements of K₀ = `New.stdLevel E n`. Here `New.stdLevel E n` is the stabiliser of the standard
lattice in the finite adelic unitary group `New.Gf E n`. A character of weight `e` and residue
characters `ψ` (`New.AutChar.HasWeight`) takes at `det k`, for `k` in K₀, the product of the `ψ w`
at the determinants of the reductions of `k`. Local values are read through `New.atPlaces P`, the
map to the components at the places of a finite set `P`, and through `New.Exchange.localChar P ξ k`,
the character `ξ |·| ^ (k / 2)` of the product of the completions at `P`. For a modulus 𝔪
(`New.Modulus`, an ideal of O_E prime to its conjugate), the reduction K₀ → GL_n(O_E/𝔪) is onto, and
a character tame for 𝔪 is given on determinants of K₀ by a character of O_E/𝔪.

## Main definitions and results

* `New.Exchange.SplitTameChar.character_detFin_eq_of_mem_stdLevel`,
  `New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel`: on determinants of `stdLevel E n`, a tame
  character is its local character at the ramified places, and `New.WeilData.upsilonU1` is trivial.
* `New.Rows.exists_reductionGL_eq`, `New.Rows.liftMod`: reduction `New.Modulus.reductionGL` :
  K₀ → GL_n(O_E/𝔪) is onto, with lifts supported at the places dividing 𝔪 and their conjugates.
* `New.Modulus.charOfTamePart`: the character of O_E/𝔪 with given components at the residue fields.
* `New.Exchange.IsTameFor`, `New.Exchange.IsTameFor.apply_det`: ν is tame for 𝔪 with character χ;
  then ν(det k) = χ(det(k mod 𝔪)) for k in K₀.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1; K₀ = G_f ∩
  GL_n(Ô) is the stabiliser of the standard lattice.
* `New.G.det`: The determinant, from the adelic unitary group of signs s (pairs of an archimedean
  and a finite part) to the adeles x of E with x x̄ = 1.
* `New.Exchange.SplitTameChar.semilocalChar`: The character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as an
  idele supported on S, extended by 0 to non-invertible elements.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Values of the local characters at determinants

* `New.Exchange.spaceChar_rankTwist`: in even rank the two twists by the splitting character cancel.
-/

namespace New.Exchange

open Matrix Fintype WeilData Gf Finset

variable {E : Type} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {P : Finset (FinPlace E)} {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ) {k : Gf E n}

/-- Given Weil data on E, `upsilonU1` is the restriction of its splitting character υ to the
norm-one ideles, a character of U(1)(𝔸) trivial on E, with trivial tame part. It is trivial on
`detFin s k`, the determinant of (1, k) in G, for every `k` in the stabiliser `stdLevel E n` of the
standard lattice Ô^n. -/
@[simp]
lemma upsilonU1_detFin_eq_one_of_mem_stdLevel [WeilData E] (hk : k ∈ stdLevel E n) :
    upsilonU1.val (detFin s k) = 1 :=
  upsilonU1_hasWeight.apply_det_eq_one hk

omit [DecidableEq n] in
/-- In even rank `n`, multiplying `ν` by `upsilonU1 ^ (n / 2)`, taking the base change and dividing
by `υ ^ n`, for the splitting character `υ`, gives the base change `ν.baseChange`, the character
t ↦ ν(t/t̄) of the ideles of E: the two twists by the splitting character cancel. -/
lemma spaceChar_rankTwist [WeilData E] {ν : AutChar E} (hn : 2 ∣ card n) :
    (rankTwist ν n).spaceChar (card n) = ν.baseChange := by
  rw [ν.spaceChar_rankTwist_eq_ite, ite_eq_left (even_iff_two_dvd.mpr hn)]

/-- An element `k` of `Gf.trivialOn n P` has component `1` at the places of `P`. -/
lemma atPlaces_eq_one_of_mem_trivialOn (hk : k ∈ Gf.trivialOn n P) : atPlaces P k = 1 := by
  -- The entries of `k` are those of `1` at every place of `P`, so are their components at `P`.
  have h_entry : ∀ w ∈ P, ∀ i j : n, (k.val.val i j) w = if i = j then 1 else 0 := by
    simpa [GeneralLinearGroup.ext_iff, atPlace, Matrix.one_apply] using hk
  ext i j w
  simp [atPlaces, evalPlaces, Matrix.one_apply, ite_apply, h_entry w.val w.property i j]

/-- The local character `localChar P ξ k` at the determinant of the components of `g` at `P` is
`ξ t * |t| ^ (k / 2)`, for the idele `t = detOn P g.val` that is `det g` at `P` and `1`
elsewhere. -/
@[simp]
lemma localChar_det (ξ : HeckeChar E) (k : ℤ) (g : Gf E n) :
    localChar P ξ k (atPlaces P g).val.det =
      ξ.val (detOn P g.val) * √(ideleAbs (detOn P g.val)) ^ k := by
  -- Both sides are products over the places `w` of `P` of `ξ (t w) * √‖t w‖ ^ k`, where `t w` is
  -- the idele with the component of the determinant of `g` at `w` and `1` elsewhere.
  let t (w : P) : (𝔸 E)ˣ := locFullIdele w.val (GeneralLinearGroup.det (atPlace w.val g))
  calc localChar P ξ k (atPlaces P g).val.det
    _ = ∏ w : P, (ξ.val (t w) * √(ideleAbs (t w)) ^ k : ℂ) := by
      rw [← GeneralLinearGroup.val_det_apply, localChar, MulChar.ofUnitHom_coe]
      simp [t, g.val.map_det, atPlaces, atPlace, ideleAbs_locFullIdele, prod_mul_distrib]
      -- The values of `ξ` agree factor by factor, by the definitions of `finPart` and
      -- `locFullIdele`.
      exact .inl rfl
    _ = ξ.val (∏ w, t w) * √(ideleAbs (∏ w, t w)) ^ k := by
      simp [t, Circle.coe_prod, Real.sqrt_prod, ideleAbs_locFullIdele, prod_zpow, prod_mul_distrib]
    _ = _ := by rw [detOn_eq_prod, ← P.prod_coe_sort]

/-- Every invertible matrix over the product of the completions at the ramified places
`𝔠.ramifiedPlaces` is the family of components at `𝔠.ramifiedPlaces` of an element of the finite
adelic unitary group supported on `𝔠.ramifiedPlaces` and its conjugate
(`supportedOn n 𝔠.ramifiedPlaces`). -/
lemma SplitTameChar.exists_atPlaces_eq (g : GL n (LocProd 𝔠.ramifiedPlaces)) :
    ∃ k ∈ supportedOn n 𝔠.ramifiedPlaces, atPlaces 𝔠.ramifiedPlaces k = g := by
  -- Place the component `c w` of `g` at each `w ∈ 𝔠.ramifiedPlaces` by `ofSplitPlaces`.
  let c (w : 𝔠.ramifiedPlaces) : GL n (LocField w.val) := g.map (Pi.evalRingHom _ w)
  refine ⟨ofSplitPlaces 𝔠.star_notMem c, ofSplitPlaces_mem_supportedOn 𝔠.star_notMem c, ?_⟩
  ext i j w : 3
  -- At `w` the element `ofSplitPlaces c` has the component `c w`.
  exact congrArg (fun A : GL n (LocField w.val) ↦ A i j) (atPlace_ofSplitPlaces 𝔠.star_notMem c w)

/-- On the determinant of an integral finite point `k`, the character `𝔠.character` of the tame
character `𝔠` of weight `μ`, ramified at the finite set `𝔠.ramifiedPlaces` of split places, is the
local character `𝔠.semilocalChar` at the determinant of the components of `k` at
`𝔠.ramifiedPlaces`. -/
lemma SplitTameChar.character_detFin_eq_of_mem_stdLevel (hk : k ∈ stdLevel E n) :
    𝔠.character.val (detFin s k) = 𝔠.semilocalChar (atPlaces 𝔠.ramifiedPlaces k).val.det := by
  simp [character_apply_of_integral, IsIntMatrix.det_mem (mem_stdLevel.mp hk), RingHom.map_det,
    atPlaces]

end New.Exchange

/-! ## Reduction of K₀ modulo 𝔪 and characters tame for a modulus -/

namespace New

open Ideal MulChar NumberField stdLevel Rows Set Modulus Function AutChar Finset Subgroup

attribute [local instance low] Fintype.ofFinite

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {𝔪 : Modulus E} {a : 𝓞 E} (g : GL n 𝔪.ResidueRing) {H : Subgroup (GL n 𝔪.ResidueRing)}

/-! ### Reduction modulo 𝔪 -/

/-- Let `𝔪` be a modulus of the CM field `E`, that is, a nonzero ideal of O_E that no prime divides
together with its conjugate. Then every `g` in GL_n(O_E/𝔪) is the reduction modulo `𝔪` of some `k`
in K₀ = `stdLevel E n`, the stabiliser of Ô^n in the finite adelic unitary group `Gf`. Moreover `k`
can be chosen supported on the places dividing `𝔪` and their conjugates, meaning its component is 1
at every other place. -/
lemma Rows.exists_reductionGL_eq :
    ∃ k : stdLevel E n, k.val ∈ Gf.supportedOn n 𝔪.places ∧ 𝔪.reductionGL k = g := by
  -- Lift the entries of `g` to `Ô` and glue their local components at `𝔪.places` via
  -- `ofSplitPlaces`.
  choose M hM using fun i j ↦ 𝔪.reduction_surjective (g i j)
  obtain ⟨S, hS⟩ := 𝔪.places.toFinite.exists_finset_coe
  have h_split (w : FinPlace E) (hw : w ∈ S) : star w ∉ S :=
    fun hw' ↦ 𝔪.isConjDisjoint_places.le_compl_right (hS.le hw) (hS.le hw')
  let Mloc (w : S) : Matrix n n (LocInt w.val) :=
    fun i j ↦ ⟨(M i j).val w, mem_Ô.mp (M i j).property w⟩
  -- The residue of `Mloc w` is the invertible matrix `g` read modulo `w`.
  have h_unit (w : S) : IsUnit (Mloc w) :=
    (Matrix.isUnit_map_iff (IsLocalRing.residue _) _).1
      ⟨g.map (modulusResidue 𝔪 (hS.le w.property)), by
        ext i j
        have h_res : reduceAt w.val (M i j) = IsLocalRing.residue _ (Mloc w i j) := rfl
        simp [← hM, h_res]⟩
  let γ (w : S) : GL n (LocField w.val) := .map (LocInt w.val).subtype (h_unit w).unit
  refine ⟨⟨ofSplitPlaces h_split γ,
      (ofSplitPlaces_mem_stdLevel h_split γ).mpr fun w ↦ ⟨(h_unit w).unit, rfl⟩⟩,
    by simpa only [← hS] using ofSplitPlaces_mem_supportedOn h_split γ, ?_⟩
  -- Reduction modulo `𝔪` only sees the components at `𝔪.places`, where the entries agree with `M`.
  ext i j
  rw [← hM]
  exact reduction_congr 𝔪 fun w hw ↦
    congrArg (fun A : GL n (LocField w) ↦ A i j) (atPlace_ofSplitPlaces h_split γ ⟨w, hS.ge hw⟩)

/-- A chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places dividing 𝔪 and their
conjugates. -/
def Rows.liftMod : stdLevel E n := (exists_reductionGL_eq g).choose

/-- The chosen lift `liftMod g` reduces modulo `𝔪` to `g`. -/
@[simp]
lemma Rows.reductionGL_liftMod : 𝔪.reductionGL (liftMod g) = g :=
  (exists_reductionGL_eq g).choose_spec.right

/-- Reduction modulo `𝔪` from `stdLevel E n` to `GL n 𝔪.ResidueRing` is surjective. -/
@[simp]
lemma Rows.reductionGL_surjective : Surjective (𝔪.reductionGL (n := n)) :=
  fun g ↦ ⟨liftMod g, reductionGL_liftMod g⟩

/-- The level cut out by a subgroup H of GL_n(O_E/𝔪): the elements of K_0 (`New.stdLevel`) whose
reduction modulo 𝔪 lies in H, as a subgroup of G_f. -/
abbrev Modulus.levelOfSubgroup (𝔪 : Modulus E) (H : Subgroup (GL n 𝔪.ResidueRing)) :
    Subgroup (Gf E n) :=
  (Subgroup.comap (reductionGL 𝔪) H).map (stdLevel E n).subtype

/-- If `a ∈ 𝔪`, the principal level of `a` (the elements of `K₀` congruent to `1` modulo `a`) lies
in the level `𝔪.levelOfSubgroup H` of every subgroup `H`. -/
lemma Modulus.principalLevel_le_levelOfSubgroup (ha : a ∈ 𝔪.ideal) :
    principalLevel n a ≤ 𝔪.levelOfSubgroup H := by
  -- An element of level `a` reduces to `1` modulo `𝔪`, because `a` reduces to `0`.
  intro k hk
  have hk_int : k ∈ stdLevel E n := hk.left
  have h_red : 𝔪.reduction (algebraMap (𝓞 E) (Ô E) a) = 0 := by simpa [← RingHom.mem_ker] using ha
  have h_one : 𝔪.reductionGL ⟨k, hk_int⟩ = 1 := map_eq_one_of_mem_principalLevel hk h_red
  exact ⟨⟨k, hk_int⟩, H.ker_le_comap _ h_one, rfl⟩

/-- `𝔪.levelOfSubgroup H` is a level: it lies in `K₀` and is open. -/
instance : IsLevel (𝔪.levelOfSubgroup H) where
  le := map_subtype_le _
  -- it contains the open principal level of the norm of `𝔪`
  isOpen := isOpen_mono (principalLevel_le_levelOfSubgroup 𝔪.ideal.absNorm_mem)
    (isOpen_principalLevel (by simp [ne_bot, absNorm_eq_zero_iff]))

/-- Let `𝔪` be a modulus of the CM field `E` and `H` a subgroup of `GL_n(O_E/𝔪)`. Let
`𝔪.levelOfSubgroup H` be the preimage of `H` under reduction mod `𝔪` inside `K₀ = stdLevel`, the
stabiliser G_f ∩ GL_n(Ô) of the standard lattice. Then the index of `𝔪.levelOfSubgroup H` in `K₀`
equals the index of `H` in `GL_n(O_E/𝔪)`. -/
lemma Modulus.stdLevelIndex_levelOfSubgroup : stdLevelIndex (𝔪.levelOfSubgroup H) = H.index := by
  simp [relIndex, subgroupOf, comap_map_eq, index_comap_of_surjective]

/-- If 𝔪 = (a), an element of K₀ has principal level a exactly when it reduces to 1 modulo 𝔪. -/
lemma Modulus.mem_principalLevel_iff (h𝔪 : 𝔪.ideal = span {a}) (k : stdLevel E n) :
    k.val ∈ principalLevel n a ↔ 𝔪.reductionGL k = 1 := by
  -- both sides say that the entries of `k - 1` are multiples of `a` in `Ô E`
  -- `↓` applies `reduction_eq_zero_iff` before simp splits `reduction (k - 1)` into a difference.
  simpa [principalLevel, h𝔪, reductionGL, stdLevel.map_eq_one, ↓reduction_eq_zero_iff, map_span,
    mem_span_singleton, dvd_def, Subtype.ext_iff, Subgroup.copy] using .rfl

/-- The chosen lift is supported at the places of the modulus and their conjugates. -/
lemma Rows.liftMod_supportedOn_places : (liftMod g).val ∈ Gf.supportedOn n 𝔪.places :=
  (exists_reductionGL_eq g).choose_spec.left

/-! ### Tame characters -/

/-- The multiplicative character x ↦ ∏_{w∣𝔪} ψ_w(x mod w) of O_E/𝔪, for characters ψ_w of the
residue fields. -/
@[simps -isSimp]
def Modulus.charOfTamePart (𝔪 : Modulus E) (ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    MulChar 𝔪.ResidueRing ℂ :=
  MulChar.mk
    { toFun x := ∏ᶠ w : places 𝔪, ψ w (modulusResidue 𝔪 w.property x)
      map_one' := by simp
      map_mul' := by simp [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib] }
    (by
      -- a non-unit lies in a maximal ideal `M`; the factor at the place under `M` vanishes
      rintro ⟨x⟩ hx
      obtain ⟨M, hM_max, hM⟩ := exists_max_ideal_of_mem_nonunits hx
      let w : places 𝔪 := ⟨⟨M.under _, inferInstance, NeZero.out⟩, le_comap_of_map_le (by simp)⟩
      refine finprod_eq_zero _ w ?_ (toFinite _)
      -- The residue of `x` at `w` is `0`, as `x` lies in the maximal ideal `M` over `w`.
      change ψ w.val (algebraMap (𝓞 E) (ResField w.val) x) = 0
      rw [algebraMap_ResField_eq_zero.mpr hM, MulChar.map_zero])

/-- ν is tame for 𝔪 with weight e and character χ: 𝔪 ≠ (1), ν has weight e and a tame part (ψ_w)
that is nontrivial exactly at the primes w dividing 𝔪, and χ = ∏_{w∣𝔪} ψ_w on O_E/𝔪. -/
def Exchange.IsTameFor {E : Type} [Field E] [CMType E] (𝔪 : Modulus E) (ν : AutChar E)
    (e : InfinitePlace E → ℤ) (χ : MulChar 𝔪.ResidueRing ℂ) : Prop :=
  Nonempty 𝔪.places ∧ ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ,
    ν.HasWeight e ψ ∧ (∀ w : FinPlace E, ψ w ≠ 1 ↔ w ∈ 𝔪.places) ∧ χ = 𝔪.charOfTamePart ψ

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {𝔪 : Modulus E} {a : 𝓞 E}
  {ν : AutChar E} {e : InfinitePlace E → ℤ} {χ : MulChar 𝔪.ResidueRing ℂ} {s : n → ℤˣ}

/-- Let `ν` be a character of `[U(1)]`, that is, an `AutChar E`, a character of U(1)(𝔸) trivial on
elements coming from E, that has weight `e` and tame part `ψ` (`HasWeight`), where `ψ` is a family
of residue-field characters ψ_w that are trivial for every finite place w not dividing the modulus
`𝔪`. Then for `k` in K₀ = `stdLevel E n`, the value of `ν` at the norm-one adele `detFin s k` is
`𝔪.charOfTamePart ψ` at the determinant of `k` mod `𝔪`. Here `𝔪.charOfTamePart ψ` is the character
x ↦ ∏_{w∣𝔪} ψ_w(x mod w) of O_E/𝔪. -/
lemma AutChar.HasWeight.apply_det_eq_charOfTamePart {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hν : HasWeight ν e ψ) (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (k : stdLevel E n) :
    ν.val (detFin s k.val) = 𝔪.charOfTamePart ψ (𝔪.reductionGL k).val.det := by
  -- `apply_det_eq_prod`: `ν (det k)` is the product over `w ∣ 𝔪` of `ψ w (det (k mod w))`.
  rw [hν.apply_det_eq_prod (ι := 𝔪.places) Subtype.val_injective (by simpa using hψ)]
  simp [charOfTamePart, Matrix.det_apply, stdLevel.reduceAt, finprod_eq_prod_of_fintype,
    reductionGL]

namespace Exchange.IsTameFor

variable (h : IsTameFor 𝔪 ν e χ)
include h

/-- If ν is tame for 𝔪 with weight e and character χ, then ν⁻¹ is so with -e and χ⁻¹. -/
lemma inv : IsTameFor 𝔪 ν⁻¹ (-e) χ⁻¹ := by
  obtain ⟨h_ne, ψ, hν, h_ram, rfl⟩ := h
  refine ⟨h_ne, ψ⁻¹, hν.inv, by simpa using h_ram, ?_⟩
  ext x
  simp [charOfTamePart_apply, inv_apply_eq_inv, finprod_eq_prod_of_fintype]

/-- Multiplying by a character of weight d with trivial tame part keeps ν tame with the same χ. -/
lemma mul {μ : AutChar E} {d : InfinitePlace E → ℤ} (hμ : μ.HasWeight d 1) :
    IsTameFor 𝔪 (ν * μ) (e + d) χ := by
  obtain ⟨h_ne, ψ, hν, h_ram, rfl⟩ := h
  exact ⟨h_ne, ψ, by simpa using hν.mul hμ, h_ram, rfl⟩

/-- If ν is tame for 𝔪 with character χ, then ν(det k) = χ(det(k mod 𝔪)) for k in K₀. -/
lemma apply_det (k : stdLevel E n) :
    ν.val (detFin s k.val) = χ (𝔪.reductionGL k).val.det := by
  obtain ⟨-, ψ, hν, h_ram, rfl⟩ := h
  exact hν.apply_det_eq_charOfTamePart (fun w hw ↦ by simpa [hw] using h_ram w) k

end Exchange.IsTameFor

end New

/-!
## The tame character on unit ideles and the idele of the uniformisers

Two facts on ideles for a tame character 𝔠 (`New.Exchange.SplitTameChar`) ramified at a finite set S
of split places.
-/

namespace New.Exchange

open Finset SemilocalField

variable {E : Type} [Field E] [CMType E] {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- For a finite idele `u` that is a unit at every place, `χ(u_S)⁻¹ · ν(u/ū) / χ(ū_S)⁻¹ = 1`.
Here `χ` is `New.Exchange.SplitTameChar.semilocalChar`, `u_S = evalPlaces 𝔠.ramifiedPlaces u`
denotes the components of `u` at `S`, and `invOnUnits χ x` is `(χ x)⁻¹` when `x` is a unit at every
place of `S`. -/
lemma SplitTameChar.invOnUnits_mul_finPart_div_star_eq_one {u : (𝔸f E)ˣ}
    (hu : u ∈ idelesUnitOff ∅) :
    invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u) * 𝔠.character.baseChange.finPart u /
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star u)) = 1 := by
  obtain ⟨u_mem, inv_mem⟩ : u.val ∈ Ô E ∧ u⁻¹.val ∈ Ô E := idelesUnitOff_empty.le hu
  -- The base change of `ν` at `u` is `ν` at the integral idele `u / star u`, whose archimedean
  -- components are `1`, so it is a value of `𝔠.semilocalChar`.
  have h_bc : 𝔠.character.baseChange.finPart u =
      (∏ v, (1 * star 1) ^ μ v) * 𝔠.semilocalChar
        (evalPlaces 𝔠.ramifiedPlaces (u * star u⁻¹.val)) :=
    𝔠.character_apply_of_integral (divStar (finIdeleIncl u)) (mul_mem u_mem (star_mem_Ô inv_mem))
  -- `u` and `star u` are units at every place, so both `invOnUnits` factors are values of `χ⁻¹`.
  suffices (𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u))⁻¹ *
    (𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u) *
      𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star u⁻¹.val))) * 𝔠.semilocalChar
        (evalPlaces 𝔠.ramifiedPlaces (star u.val)) = 1 by
    simpa [h_bc, invOnUnits, isIntegralUnit_iff_v_eq_one, mem_idelesUnitOff.mp hu]
  -- `star u⁻¹ * star u = 1`, and `χ (u_S) ≠ 0` since `u_S` is a unit.
  simp [mul_assoc, ← map_mul, ← star_mul, MulChar.apply_eq_zero_iff, IsUnit.map]

/-- There is a finite idele `c` with component `1` outside `S̄` (the conjugates of
`S = 𝔠.ramifiedPlaces`), whose conjugate has at `S` the chosen uniformisers `ϖ` (the uniformiser
`SemilocalField.ϖ` of the product `LocProd S` of the completions at `S`), and whose inverse has
absolute value `finIdeleAbs c⁻¹ = ∏_{w∈S} q_w`, with `q_w` the order of the residue field at `w`. -/
lemma exists_idele_star_eq_uniformizer :
    ∃ c : (𝔸f E)ˣ, (∀ v : FinPlace E, star v ∉ 𝔠.ramifiedPlaces → c.val v = 1) ∧
      evalPlaces 𝔠.ramifiedPlaces (star c.val) = (ϖ : (LocProd 𝔠.ramifiedPlaces)ˣ).val ∧
      finIdeleAbs c⁻¹ = ∏ i : 𝔠.ramifiedPlaces, ↑i.val.q := by
  classical
  let b : (𝔸f E)ˣ := ∏ v ∈ 𝔠.ramifiedPlaces, locIdele v (uniformizer v)
  -- The unconjugated idele has the chosen uniformisers at the ramified places.
  have h_at (v : FinPlace E) :
      ideleAt v b = if v ∈ 𝔠.ramifiedPlaces then uniformizer v else 1 :=
    ideleAt_prod_locIdele 𝔠.ramifiedPlaces uniformizer
  -- Take the conjugate of the uniformiser idele `b`.
  refine ⟨star b, fun v hv ↦ ?_, funext fun i ↦ ?_, ?_⟩
  · -- The component of `star b` at `v` is the conjugate of the component of `b` at `star v`,
    -- which is `1` since `star v` is outside `𝔠.ramifiedPlaces`.
    rw [show (star b).val = star b.val from rfl, finAdele_star_apply]
    simpa [ideleAt, hv] using congrArg (fun x : (LocField (star v))ˣ ↦
      conjLoc (star_star v) x.val) (h_at (star v))
  · simpa [evalPlaces, ideleAt, ϖ, i.property] using
      congrArg Units.val (h_at i.val)
  · rw [Finset.prod_coe_sort 𝔠.ramifiedPlaces (fun v ↦ (v.q : ℝ))]
    simp [b, star_locIdele, norm_locField_eq_q_zpow]

end New.Exchange

end
