module

public import New.Congruences.Lifting.ExponentLattices

/-!
# Sides of a pairing and the pairing lemma for cup products

A side `New.Lift.KummerChart.PairingSide` consists of a lattice Y, a lattice C (`paramLattice`) and
an O-linear map α (`cocycleMap`) from C to the crystalline cocycles Z_f(Y)
(`New.Period.crysCocycles`). These cocycles define an extension of the trivial lattice on
`S.paramLattice` by Y. All lattices are tensored with W(C^♭), on which ℤ × Γ acts with φ the
Frobenius, and `P` is a pairing of the lattices of two sides modulo p^m. The pairing lemma shows
that, for cocycles that pair safely, safe moves from (φx, φx') to (x, x') make a multiple `p ^ e` of
their cup product, read in ℚ̄_p^×, a coboundary.

The ideals J_l(i) and the elements `p ^ κ * E ^ s` and `z ^ a` killing the cokernel on Kisin modules
are proved in `New.Congruences.Lifting.KisinCokernelBound`.

## Main definitions and results

* `New.Lift.Pairing.IsSafe`: a pair is safe if `p ^ e` times its pairing is small, that is, lies in
  the image `New.Lift.smallPart` of W(𝔪^♭).
* `New.Lift.Pairing.IsScaledCupCoboundary`: the cup product of the cocycles `S.cocycleMap c` and
  `p ^ e • S'.cocycleMap c'` is a coboundary.
* `New.Lift.Pairing.IsScaledCupCoboundary.of_isSafePath`: the pairing lemma, which derives this from
  a path of safe moves.

Notions from other files:
* `New.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `New.Lift.KummerChart.JumpLattice`: a finite free O-module with an action of Γ, crystalline over
  the subgroup Γ' of the chart, with a finite set `jumpSet i` of integers holding its jumps at each
  letter i. Its `Ambient` is its tensor product with W(C^♭).
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart: the multiplicative group of the
  field with p^f elements inside C^♭, where f is the number `k.f` of the chart.
-/

@[expose] public section

noncomputable section

/-! ## The pairing lemma for scaled cup products -/

namespace New.Lift

open Period KummerChart Topology crysCocycles FrobGroup Submodule Selmer IsLocallyConstant Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] {O : Coeffs}

/-- One side of a pairing: a lattice Y (`kerLattice`), a lattice C (`paramLattice`), an O-linear map
α (`cocycleMap`) from C to the crystalline cocycles Z_f(Y), and for each letter a finite set of
integers that contains 0. -/
structure KummerChart.PairingSide (O : Coeffs) extends kerLattice : JumpLattice O where
  /-- The lattice C that parametrises the cocycles. -/
  paramLattice : GalLattice O Γ
  /-- An O-linear map from C to the crystalline cocycles Z_f(Y). -/
  cocycleMap : paramLattice →ₗ[O] crysCocycles ρ
  /-- Each jump set of the side contains 0. -/
  zero_mem (i : Letter) : 0 ∈ jumpSet i

section

variable {k} (S S' : PairingSide O)

/-- For a side S, the lattice datum formed by the extension of the trivial lattice on
`S.paramLattice` by Y given by the cocycles of S. At each letter it has the jump set of S; at each
embedding of O into ℂ_p its set `embJumps` is that of S with 0 added. The field `inClass` says that
the extension is crystalline over Γ' with its jumps in these sets. -/
abbrev KummerChart.PairingSide.extensionLattice : JumpLattice O where
  toGalLattice := ⟨S.Carrier × S.paramLattice.Carrier, extensionRep S.cocycleMap⟩
  jumpSet := S.jumpSet
  embJumps g := insert 0 (S.embJumps g)
  inClass := by
    refine ⟨isAdmissible_extensionRep _ S.inClass.1, fun g u hu ↦ ?_, nofun⟩
    -- A nonzero jump of the extension is a jump of the lattice of `S`.
    simpa [or_iff_not_imp_left] using fun hu₀ : u ≠ 0 ↦
      S.inClass.2.1 g u (ne_bot_of_le_ne_bot hu (jump_extensionRep_le _ hu₀))
  embJumps_subset h := insert_subset (S.zero_mem _) (S.embJumps_subset h)

/-- For a side S, the lattice datum formed by C with trivial action of Γ, with jump set {0} at
every letter and at every embedding of O into ℂ_p. The latter is written {−0}, the case c = 0 of
the jump −c of the c-th power of the cyclotomic character. -/
abbrev KummerChart.PairingSide.trivialLattice : JumpLattice O where
  toGalLattice := ⟨S.paramLattice, 1⟩
  jumpSet _ := {0}
  embJumps _ := {-0}
  inClass := InClass.of_cyclotomic_pow 0 (by simp)
  embJumps_subset := by simp

/-- The projection from the extension of C by Y onto the trivial lattice C, as an equivariant
map of lattice data. -/
abbrev KummerChart.PairingSide.projTrivial : S.extensionLattice.Hom S.trivialLattice :=
  ⟨LinearMap.snd O S.Carrier S.paramLattice.Carrier, fun _ ↦ rfl⟩

/-- For a side S, the W(C^♭)-linear extension of the projection of Y × C onto Y, from the ambient
module of the extension lattice to that of Y. -/
abbrev KummerChart.PairingSide.wittFst : S.extensionLattice.Ambient →ₗ[WittCFlat]
  S.kerLattice.Ambient :=
  S.extensionLattice.wittMap S.kerLattice (LinearMap.fst O S.Carrier S.paramLattice.Carrier)

/-- For two sides S, S', the lattice datum Y ⊗_O Y' with, at each letter i, the sumset U(i) + U'(i)
of their integer sets. -/
abbrev KummerChart.PairingSide.tensorLattice : JumpLattice O where
  toGalLattice := S.toGalLattice.tensor S'.toGalLattice
  jumpSet i := (S.jumpSet i).image₂ (· + ·) (S'.jumpSet i)
  embJumps g := (S.embJumps g).image₂ (· + ·) (S'.embJumps g)
  inClass := S.inClass.tensor S'.inClass
  embJumps_subset h := by grw [S.embJumps_subset h, S'.embJumps_subset h]

end

variable {k} {S S' : PairingSide O} {e : ℕ} (P : Pairing S.toGalLattice S'.toGalLattice)
  (n : FrobGroup Γ)

/-- The third side of a pairing P. Its lattice is the Tate dual Hom(Y ⊗ Y', O(1)), and
`paramLattice` = O maps 1 to `P.cocycle`, the crystalline cocycle c with gψ − ψ = p^m c(g) for the
form ψ of P. The jump sets are {0} ∪ {−u − u' − 1 : u ∈ `S.jumpSet i`, u' ∈ `S'.jumpSet i`} at the
letters i; at the embeddings of O into ℂ_p (`embJumps`) they are formed in the same way, without
adding 0. -/
abbrev Pairing.tateDualSide : PairingSide O :=
  let T := S.tensorLattice S'
  { toGalLattice := T.toGalLattice.tateDual
    jumpSet i := insert 0 ((T.jumpSet i).image fun u ↦ -u - 1)
    embJumps g := (T.embJumps g).image fun u ↦ -u - 1
    inClass := T.inClass.dual
    embJumps_subset h :=
      (Finset.image_subset_image (T.embJumps_subset h)).trans (Finset.subset_insert 0 _)
    paramLattice := ⟨O, 1⟩
    cocycleMap := LinearMap.toSpanSingleton O _ P.cocycle
    zero_mem := by simp }

/-- The W(C^♭)-bilinear extension of the pairing Y × Y' → ℤ/p^m(1) of P to a pairing of
W(C^♭) ⊗ Y and W(C^♭) ⊗ Y' with values in W(C^♭) ⊗ ℤ/p^m(1). Here `DiagTensor T` is W(C^♭) ⊗ T
over ℤ_p, `overZp` reads a representation over O as one over ℤ_p, and `charRep M χ` is M with Γ
acting through the cyclotomic character χ. -/
abbrev Pairing.wittPairing :
    DiagTensor (Rep.of (overZp S.ρ)) →ₗ[WittCFlat] DiagTensor (Rep.of (overZp S'.ρ)) →ₗ[WittCFlat]
      DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)) :=
  DiagTensor.pair P.modPairing

/-- The pair (w, y) of elements of the ambient modules of the two extension lattices is safe: p^e
times the pairing of their components in W(C^♭) ⊗ Y and W(C^♭) ⊗ Y' lies in `New.Lift.smallPart`,
the image of W(𝔪^♭). -/
def Pairing.IsSafe (e : ℕ) (w : S.extensionLattice.Ambient) (y : S'.extensionLattice.Ambient) :
    Prop :=
  p ^ e • P.wittPairing (S.wittFst w) (S'.wittFst y) ∈ smallPart P.exponent

/-- The move of the first side by `y` is safe while `x'` is at rest: for every `g` in `k.galMonoid`
(the elements (0, g) with g in Γ'), the pair `(y, g • x' - x')` is safe. -/
def Pairing.IsSafeMoveFst (e : ℕ) (y : S.extensionLattice.Ambient)
    (x' : S'.extensionLattice.Ambient) : Prop :=
  ∀ g : k.galMonoid, P.IsSafe e y (g • x' - x')

/-- The move of the second side by `y'` is safe while `x` is at rest: for every `g` in
`k.galMonoid`, the pair `(g • x - x, g • y')` is safe. -/
def Pairing.IsSafeMoveSnd (e : ℕ) (x : S.extensionLattice.Ambient)
    (y' : S'.extensionLattice.Ambient) : Prop :=
  ∀ g : k.galMonoid, P.IsSafe e (g • x - x) (g • y')

/-- Four safe moves lead from `(y, y')` by `(w, y')`, `(w, w')` and `(x, w')` to `(x, x')`. -/
structure Pairing.IsSafePath (e : ℕ) (y w x : S.extensionLattice.Ambient)
    (y' w' x' : S'.extensionLattice.Ambient) : Prop where
  /-- The first side moves between `y` and `w` with `y'` at rest. -/
  isSafeMoveFst_start : P.IsSafeMoveFst e (y - w) y'
  /-- The second side moves between `y'` and `w'` with `w` at rest. -/
  isSafeMoveSnd_start : P.IsSafeMoveSnd e w (y' - w')
  /-- The first side moves between `w` and `x` with `w'` at rest. -/
  isSafeMoveFst_end : P.IsSafeMoveFst e (w - x) w'
  /-- The second side moves between `w'` and `x'` with `x` at rest. -/
  isSafeMoveSnd_end : P.IsSafeMoveSnd e x (w' - x')

/-- The conclusion of the pairing lemma. For every topology on Γ for which the map to G_p is an open
embedding, the cup product of the cocycles `S.cocycleMap c` and `p ^ e • S'.cocycleMap c'`, read in
ℚ̄_p^×, is the coboundary of a continuous cochain (`New.Lift.Pairing.IsCupCoboundary`). -/
def Pairing.IsScaledCupCoboundary (e : ℕ) (c : S.paramLattice.Carrier)
    (c' : S'.paramLattice.Carrier) : Prop :=
  ∀ ⦃_ : TopologicalSpace Γ⦄, IsOpenEmbedding Γ.overGp.toGp → P.IsCupCoboundary (S.cocycleMap c)
    (p ^ e • S'.cocycleMap c')

/-- For `n` in ℤ × Γ and `x` in the extension lattice tensored with W(C^♭), the Y-component of
`n • x` is `n` applied to the Y-component of `x`, plus the cocycle of the Γ-component of `n` at
the C-component of `n • x`. -/
lemma wittFst_smul (x : S.extensionLattice.Ambient) :
    S.wittFst (n • x) = n • S.wittFst x + S.trivialLattice.wittMap S.kerLattice
      (LinearMap.fst O.O S.Carrier S.paramLattice.Carrier ∘ₗ extensionRep S.cocycleMap
        (FrobGroup.snd n) ∘ₗ
        LinearMap.inr O.O S.Carrier S.trivialLattice.Carrier) (n • S.projTrivial.wittMap x) := by
  -- Both sides are additive in `x`; on a pure tensor this is the formula for `extensionRep`.
  revert x
  refine diagTensor_induction (fun a t ↦ ?_) (fun x y hx hy ↦ by
    simp only [smul_add, map_add, hx, hy]; abel)
  have h_fst : (extensionRep S.cocycleMap (FrobGroup.snd n) t).1 = S.ρ (FrobGroup.snd n) t.1 +
      (extensionRep S.cocycleMap (FrobGroup.snd n) (0, t.2)).1 := by simp [extensionRep]
  simp [h_fst]

/-- The extended pairing of a pairing P commutes with the action of ℤ × Γ. -/
lemma Pairing.smul_wittPairing (x : DiagTensor (Rep.of (overZp S.ρ)))
    (y : DiagTensor (Rep.of (overZp S'.ρ))) :
    n • P.wittPairing x y = P.wittPairing (n • x) (n • y) :=
  (baseChangePairing_map _ (P.modPairing_rho (FrobGroup.snd n)) x y).symm

/-- The discrete `Γ`-module `ℚ̄_p^×` obtained by restricting `unitsModule` along an open
embedding `Γ → G_p`. -/
private noncomputable abbrev unitsModuleOn [TopologicalSpace Γ]
    (hj : IsOpenEmbedding Γ.overGp.toGp) : DiscreteModule ℤ Γ :=
  (unitsModule (Gp p) (K := ℚ_[p]) (Ω := PadicAlgCl p)).restrictAlong ⟨toGp, hj.continuous⟩

/-- The mod-`p^m` cup product `(g, h) ↦ P.modPairing (a g) (S'.ρ g (a' h))` of two cochains. -/
private noncomputable abbrev Pairing.modCup (a : Γ → S.Carrier) (a' : Γ → S'.Carrier)
    (q : Γ × Γ) : QuotSpan ((p : ℤ_[p]) ^ P.exponent) :=
  P.modPairing (a q.1) (S'.ρ q.1 (a' q.2))

/-- The mod-`p^m` cup product of two crystalline cocycles `a` and `a'`, mapped into `ℚ̄_p^×` via
`zmodPowToUnits`, is a continuous 2-cocycle on `Γ`. Near `1` crystalline cocycles take values in
`p ^ m` times the lattice (`h_dvd`), so moving the arguments a little changes the cup product only
by multiples of `p ^ m`, which vanish mod `p ^ m`: the cup product is locally constant. The cocycle
identity comes from those of `a` and `a'` and the `Γ`-equivariance of the pairing. -/
private lemma Pairing.modCup_mem_Z2 [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding Γ.overGp.toGp)
    {a : Γ → S.Carrier} {a' : Γ → S'.Carrier} (ha : a ∈ crysCocycles S.ρ)
    (ha' : a' ∈ crysCocycles S'.ρ)
    (h_dvd : ∀ {T : PairingSide O} {z : Γ → T.Carrier}, z ∈ crysCocycles T.ρ →
      ∀ᶠ g in 𝓝 (1 : Γ), ∃ v : T.Carrier, z g = p ^ P.exponent • v) :
    zmodPowToUnits P.exponent ∘ P.modCup a a' ∈ Z2 (unitsModuleOn hj).ρ := by
  -- `P.modCup a a'` is locally constant, as all changes near `1` are multiples of `p ^ m`, and is a
  -- cocycle.
  refine ⟨((iff_eventually_eq _).2 fun q ↦ ?_).continuous, ?_⟩
  · rw [← map_mul_left_nhds_one q]
    refine (((h_dvd ha).and (h_dvd (coboundary_mem (a' q.2)))).prod_nhds (h_dvd ha')).mono ?_
    rintro ⟨g, h⟩ ⟨⟨⟨z, hz⟩, u, hu⟩, z', hz'⟩
    -- `↓`, as the multiples would otherwise become products first.
    simp [Pairing.modCup, apply_mul ha, apply_mul ha', hz, hz', eq_add_of_sub_eq hu,
      ↓nsmul_quot_eq_zero]
  · -- `nsmul_eq_mul` would hide the multiples that `nsmul_zmodPowToUnits` removes.
    simp [unitsModuleOn, Pairing.modCup, map_cyclotomicGp_smul _ nsmul_zmodPowToUnits, apply_mul ha,
      apply_mul ha', modPairing_rho, Units.smul_def, -nsmul_eq_mul]

/-- Let `Γ` map to G_p by an open embedding (`hj`), and let `a` and `a'` be crystalline cocycles of
the lattices Y and Y' of the sides `S` and `S'`. If on `k.subgroup` their cup product under `P` is
the coboundary of a function `κ` that vanishes near `1`, then `P.IsCupCoboundary a a'`: on all of
`Γ` the image of the cup product in ℚ̄_p^× is the coboundary of a continuous cochain. -/
lemma Pairing.isCupCoboundary_of_eq_coboundary [TopologicalSpace Γ]
    (hj : IsOpenEmbedding Γ.overGp.toGp) (a : crysCocycles S.ρ) (a' : crysCocycles S'.ρ)
    (κ : k.subgroup → QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hκ_near : ∀ᶠ h : k.subgroup in 𝓝 1, κ h = 0)
    (h_coboundary : ∀ g h : k.subgroup,
      P.modPairing ((a : Γ → S.Carrier) g) (S'.ρ g ((a' : Γ → S'.Carrier) h)) =
        charRep (QuotSpan ((p : ℤ_[p]) ^ P.exponent)) χ (g : Γ) (κ h) - κ (g * h) + κ g) :
    P.IsCupCoboundary a a' := by
  -- The class of the cup product on `Γ` is killed by the index of `k.subgroup`; it is also killed
  -- by `p ^ m`, and the two are coprime.
  have h_local := isLocalGalois_of_isOpenEmbedding hj
  have h_dvd {T : PairingSide O} {z : Γ → T.Carrier} (hz : z ∈ crysCocycles T.ρ) :
      ∀ᶠ g in 𝓝 (1 : Γ), ∃ v : T.Carrier, z g = p ^ P.exponent • v :=
    (nearOne_eq_nhds_one hj).ge (eventually_eq_pow_smul T.inClass.isPotentiallyCrystalline hz
      P.exponent)
  rcases a, a' with ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩
  have h_open : IsOpen (k.subgroup : Set Γ) :=
    k.subgroup.isOpen_of_mem_nhds (g := 1)
      ((nearOne_eq_nhds_one hj).ge (k.nearOne_le Subtype.property))
  -- The cocycle is read in `ℚ̄_p^×` as a discrete `Γ`-module, through `zmodPowToUnits`.
  have h_cocycle : zmodPowToUnits P.exponent ∘ P.modCup a a' ∈ Z2 (unitsModuleOn hj).ρ :=
    P.modCup_mem_Z2 hj ha ha' h_dvd
  let cls : (unitsModuleOn hj).H2 := ⟦⟨zmodPowToUnits P.exponent ∘ P.modCup a a', h_cocycle⟩⟧
  -- Near `1` both `κ h` and the cup product at `(g, h)` vanish, so `κ` is locally constant.
  have h_cont : Continuous (zmodPowToUnits P.exponent ∘ κ) := by
    refine (isLocallyConstant_of_eventually_mul
      (.mono (hκ_near.and (continuousAt_subtypeVal (h_dvd ha'))) ?_)).continuous
    rintro h ⟨hκ_zero, z', hz'⟩ g
    have h_eq : κ (g * h) = κ g := by
      simpa [hz', ↓nsmul_quot_eq_zero, hκ_zero, eq_neg_add_iff_add_eq] using h_coboundary g h
    simp [h_eq]
  -- On `k.subgroup` the cocycle is the coboundary of `zmodPowToUnits P.exponent ∘ κ`.
  have h_units (g h : k.subgroup) : zmodPowToUnits P.exponent (P.modCup a a' (g, h)) =
      (unitsModuleOn hj).ρ g (zmodPowToUnits P.exponent (κ h)) -
        zmodPowToUnits P.exponent (κ (g * h)) + zmodPowToUnits P.exponent (κ g) := by
    simpa [unitsModuleOn, Pairing.modCup, charRep, map_cyclotomicGp_smul _ nsmul_zmodPowToUnits]
      using congrArg (zmodPowToUnits P.exponent) (h_coboundary g h)
  -- The class restricts to zero on `k.subgroup`, so the index kills it (corestriction).
  have h_index : k.subgroup.index • cls = 0 := by
    have h_res : (unitsModuleOn hj).resH2 k.subgroup cls = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨_, h_cont, h_units⟩
    exact (unitsModuleOn hj).index_smul_eq_zero_of_resH2 ⟨k.subgroup, h_open⟩ h_res
  have h_pow : p ^ P.exponent • cls = 0 := by
    have h_kill : p ^ P.exponent • (⟨_, h_cocycle⟩ : Z2 (unitsModuleOn hj).ρ) = 0 := by
      exact Subtype.ext (funext fun q ↦ nsmul_zmodPowToUnits (P.modCup a a' q))
    exact congrArg (Quotient.mk _) h_kill
  have h_zero : cls = 0 :=
    (nsmul_eq_zero_iff_of_coprime (k.index_coprime.pow_right _)).1 ⟨h_index, h_pow⟩
  exact Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h_zero)

/-- `smul_comm` oriented for `simp`: an element of `FrobGroup Γ` moves inside any commuting
scalar `a`. -/
lemma smul_smul_frobGroup_comm {N M : Type} [SMul N M] [SMul (FrobGroup Γ) M]
    [SMulCommClass (FrobGroup Γ) N M] (a : N) (z : M) : n • a • z = a • n • z :=
  smul_comm n a z

/-- Specialization of `wittFst_smul` when `x` projects to `p ^ e₁ • (1 ⊗ c)`. -/
private lemma wittFst_smul_of_projTrivial {e₁ : ℕ} {c : S.paramLattice}
    {x : S.extensionLattice.Ambient}
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c) :
    S.wittFst (n • x) = n • S.wittFst x +
      p ^ e₁ • DiagTensor.mk 1 ((S.cocycleMap c).val (FrobGroup.snd n)) := by
  simp [wittFst_smul, hx, smul_smul_frobGroup_comm, extensionRep]

/-- Frobenius commutes with `S.wittFst`. -/
private lemma wittFst_phi_smul (x : S.extensionLattice.Ambient) :
    S.wittFst (φ • x) = φ • S.wittFst x := by
  revert x
  exact diagTensor_induction (by simp)

/-- Near `1` (the filter `nearOne Γ`) the group fixes each element of W(C^♭) ⊗ ℤ/p^m(1) up to an
element of `smallPart m`, the image of W(𝔪^♭). -/
lemma eventually_smul_sub_mem_smallPart {m : ℕ}
    (y : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :
    ∀ᶠ g : Γ in nearOne Γ, inr g • y - y ∈ smallPart m := by
  -- The cyclotomic character is trivial modulo `p ^ m` near `1`.
  have h_crys : IsAdmissible (charRep ℤ_[p] (χ : Γ →* ℤ_[p]ˣ)) (nearOne Γ) :=
    isAdmissible_of_cyclotomicGp_zpow 1 fun g a ↦ by simp [charRep]
  have h_mod (t : Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) (χ : Γ →* ℤ_[p]ˣ))) :
      ∀ᶠ g : Γ in nearOne Γ, ∃ w : QuotSpan ((p : ℤ_[p]) ^ m),
        charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ g t - t = p ^ m • w := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
    filter_upwards [eventually_eq_pow_smul h_crys (coboundary_mem a) m] with g ⟨w, hw⟩
    exact ⟨Ideal.Quotient.mk _ w, congrArg (Ideal.Quotient.mk _) hw⟩
  exact TateTwist.eventually_map_smul_sub_mem_smallPart h_mod LinearMap.id y

/-- `p ^ e` times the `W(C^♭)`-bilinear extension of `P.modPairing`, evaluated on the `Y`-component
`S.wittFst z` of an element `z` in `S.extensionLattice.Ambient`. -/
def Pairing.scaledWittPairing (e : ℕ) (z : S.extensionLattice.Ambient) :
    DiagTensor (Rep.of (overZp S'.ρ)) →ₗ[WittCFlat]
      DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)) :=
  p ^ e • P.wittPairing (S.wittFst z)

/-- The natural cochain `g ↦ B (g • x) (g • S'.wittFst x') - g • B x (S'.wittFst x') -
B x (S'.wittFst (g • x' - x'))` on `FrobGroup Γ` of the lifts `x` and `x'`, where
`B = P.scaledWittPairing e`, corrected by the coboundary `g • y - y` of `y`. -/
def Pairing.correctedCochain (e : ℕ) (x : S.extensionLattice.Ambient)
    (x' : S'.extensionLattice.Ambient)
    (y : DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (g : FrobGroup Γ) :
    DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)) :=
  P.scaledWittPairing e (g • x) (g • S'.wittFst x') -
    g • (P.scaledWittPairing e x (S'.wittFst x') - y) -
    P.scaledWittPairing e x (S'.wittFst (g • x' - x')) - y

/-- A step of the pairing lemma. Let `x`, `w` lie over `p ^ e₁ • c` and `x'`, `w'` over
`p ^ e₂ • c'`, and let `y` solve `(φ - 1) y = B w (φ x' - w') + B x (w' - x')`, where
`B = P.scaledWittPairing e`. If the moves are safe (`h_path`), then for `g` in `k.subgroup` the
value of `P.correctedCochain e x x' y` at `g` is fixed by `φ` up to an element of
`smallPart P.exponent`, the image of `W(𝔪^♭)`. -/
lemma Pairing.phi_smul_sub_mem_smallPart {e₁ e₂ : ℕ} {c : S.paramLattice} {c' : S'.paramLattice}
    {x w : S.extensionLattice.Ambient} {x' w' : S'.extensionLattice.Ambient}
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hw : S.projTrivial.wittMap w = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (hw' : S'.projTrivial.wittMap w' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_path : P.IsSafePath e (φ • x) w x (φ • x') w' x')
    (y : DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hy : P.scaledWittPairing e w (S'.wittFst (φ • x' - w')) +
        P.scaledWittPairing e x (S'.wittFst (w' - x')) = φ • y - y)
    (g : k.subgroup) :
    φ • P.correctedCochain e x x' y (inr (g : Γ)) - P.correctedCochain e x x' y (inr (g : Γ)) ∈
      smallPart P.exponent := by
  -- The left side is a signed sum of the pairings of the four safe moves.
  let g₀ : k.galMonoid := ⟨inr (g : Γ), g, rfl⟩
  -- As `g` commutes with `φ`, the defining equation of `y` rewrites the part of `correctedCochain`
  -- that has `y`.
  have h_y : φ • (inr (g : Γ) • y - y) - (inr (g : Γ) • y - y) =
      inr (g : Γ) • (P.scaledWittPairing e w (S'.wittFst (φ • x' - w')) +
          P.scaledWittPairing e x (S'.wittFst (w' - x'))) -
        (P.scaledWittPairing e w (S'.wittFst (φ • x' - w')) +
          P.scaledWittPairing e x (S'.wittFst (w' - x'))) := by
    rw [hy]
    simp only [smul_sub, smul_smul, (commute_phi _).eq]
    abel
  have h_moves : φ • P.correctedCochain e x x' y (inr (g : Γ)) -
        P.correctedCochain e x x' y (inr (g : Γ)) =
      P.scaledWittPairing e (g₀ • w - w) (S'.wittFst (g₀ • (φ • x' - w'))) -
        P.scaledWittPairing e (φ • x - w) (S'.wittFst (g₀ • φ • x' - φ • x')) -
        P.scaledWittPairing e (w - x) (S'.wittFst (g₀ • w' - w')) +
        P.scaledWittPairing e (g₀ • x - x) (S'.wittFst (g₀ • (w' - x'))) := by
    -- What is left after inserting `h_y` follows from the bilinearity of `P.scaledWittPairing e`.
    linear_combination (norm := skip) h_y
    simp +zetaDelta [k.galMonoid.smul_def, scaledWittPairing, correctedCochain,
      wittFst_smul_of_projTrivial (inr (g : Γ)) hx, wittFst_smul_of_projTrivial (inr (g : Γ)) hw,
      wittFst_smul_of_projTrivial (inr (g : Γ)) hx', wittFst_smul_of_projTrivial (inr (g : Γ)) hw',
      wittFst_smul_of_projTrivial (inr (g : Γ) * φ) hx', wittFst_phi_smul,
      smul_smul_frobGroup_comm, (commute_phi _).eq, smul_smul, smul_sub, smul_wittPairing,
      sub_eq_zero]
    abel
  rw [h_moves]
  exact add_mem (sub_mem (sub_mem (h_path.isSafeMoveSnd_start g₀) (h_path.isSafeMoveFst_start g₀))
    (h_path.isSafeMoveFst_end g₀))
    (h_path.isSafeMoveSnd_end g₀)

/-- A step of the pairing lemma. Let `x`, `x'` lie over `p ^ e₁ • c`, `p ^ e₂ • c'`, and suppose
that for all `g`, `h` in `Γ'` `p ^ e₃` times the pairing of `g x - x` and `g (h x' - x')` is small
(`IsSafeMoveSnd`). Let `p ^ e = p ^ (e₁ + e₂ + e₃) * r`. If on `k.subgroup` each
`P.correctedCochain e₃ x x' y (inr g)` is the constant `1 ⊗ κ g` up to a small element, then on
`k.subgroup` the cup product of `S.cocycleMap c` and `S'.cocycleMap c'`, times `p ^ e`, is `r`
times the coboundary of `κ`. -/
lemma Pairing.nsmul_modPairing_eq_coboundary {e₁ e₂ e₃ r : ℕ} {c : S.paramLattice}
    {c' : S'.paramLattice} {x : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient}
    (hr : p ^ e = p ^ (e₁ + e₂ + e₃) * r)
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_cocycles : ∀ h : k.galMonoid, P.IsSafeMoveSnd e₃ x (h • x' - x'))
    (y : DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (κ : k.subgroup → QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hκ : ∀ g : k.subgroup,
      P.correctedCochain e₃ x x' y (inr (g : Γ)) - DiagTensor.mk 1 (κ g) ∈ smallPart P.exponent)
    (g h : k.subgroup) :
    p ^ e • P.modPairing ((S.cocycleMap c : Γ → S.Carrier) g)
      (S'.ρ g ((S'.cocycleMap c' : Γ → S'.Carrier) h)) =
      r • (charRep (QuotSpan ((p : ℤ_[p]) ^ P.exponent)) χ (g : Γ) (κ h) - κ (g * h) + κ g) := by
  -- Expand the coboundary of `correctedCochain`, then replace it by the constants `1 ⊗ κ`: the
  -- error is a small constant, so it vanishes.
  have h_cup : DiagTensor.mk 1 (p ^ (e₁ + e₂ + e₃) • P.modPairing ((S.cocycleMap c).val g)
      (S'.ρ g ((S'.cocycleMap c').val h))) =
        P.scaledWittPairing e₃ (inr g.val • x - x)
            (S'.wittFst (inr g.val • (inr h.val • x' - x'))) +
          (inr g.val • P.correctedCochain e₃ x x' y (inr h.val) -
            P.correctedCochain e₃ x x' y (inr (g * h).val) +
            P.correctedCochain e₃ x x' y (inr g.val)) := by
    -- `nsmul_eq_mul` would turn the multiples into products before `smul_smul` can collect them.
    simp [scaledWittPairing, correctedCochain, wittFst_smul_of_projTrivial _ hx,
      wittFst_smul_of_projTrivial _ hx', smul_smul_frobGroup_comm,
      apply_mul (S.cocycleMap c).property, apply_mul (S'.cocycleMap c').property, pow_add,
      mul_comm, mul_left_comm, mul_assoc, -nsmul_eq_mul, smul_sub, smul_smul, smul_wittPairing]
    abel
  let δ (g : k.subgroup) := P.correctedCochain e₃ x x' y (inr g.val) - DiagTensor.mk 1 (κ g)
  have h_δ : inr g.val • δ h - δ (g * h) + δ g ∈ smallPart P.exponent :=
    add_mem (sub_mem (smul_mem_smallPart g.val (hκ h)) (hκ (g * h))) (hκ g)
  have h_diff : DiagTensor.mk 1 (p ^ (e₁ + e₂ + e₃) • P.modPairing ((S.cocycleMap c).val g)
      (S'.ρ g ((S'.cocycleMap c').val h)) - (charRep _ χ g.val (κ h) - κ (g * h) + κ g)) =
        P.scaledWittPairing e₃ (inr g.val • x - x)
            (S'.wittFst (inr g.val • (inr h.val • x' - x'))) +
          (inr g.val • δ h - δ (g * h) + δ g) := by
    rw [map_sub, h_cup]
    simp [δ, smul_sub]
    abel
  have h_small : P.scaledWittPairing e₃ (inr g.val • x - x)
        (S'.wittFst (inr g.val • (inr h.val • x' - x'))) ∈ smallPart P.exponent :=
    h_cocycles ⟨_, h, rfl⟩ ⟨_, g, rfl⟩
  have h_eq : p ^ (e₁ + e₂ + e₃) • P.modPairing ((S.cocycleMap c).val g)
      (S'.ρ g ((S'.cocycleMap c').val h)) = charRep _ χ g.val (κ h) - κ (g * h) + κ g := by
    refine eq_of_sub_eq_zero (TateTwist.eq_zero_of_mk_one_mem_smallPart ?_)
    simpa only [h_diff] using add_mem h_small h_δ
  rw [hr, mul_comm (p ^ (e₁ + e₂ + e₃)) r, mul_smul, h_eq]

/-- For any topology on `Γ` in which `Γ → G_p` is an open embedding, if
`P.correctedCochain e₃ x x' y (inr g) - 1 ⊗ κ g` lies in `smallPart P.exponent` for all
`g ∈ k.subgroup`, then `κ` vanishes on a neighbourhood of `1` in `k.subgroup`. -/
lemma Pairing.eventually_eq_zero_of_sub_mk_one_mem_smallPart [TopologicalSpace Γ]
    (hj : IsOpenEmbedding Γ.overGp.toGp) {e₁ e₂ e₃ : ℕ} {c : S.paramLattice}
    {c' : S'.paramLattice} {x : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient}
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (y : DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (κ : k.subgroup → QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hκ : ∀ g : k.subgroup,
      P.correctedCochain e₃ x x' y (inr (g : Γ)) - DiagTensor.mk 1 (κ g) ∈ smallPart P.exponent) :
    ∀ᶠ h : k.subgroup in 𝓝 1, κ h = 0 := by
  have h_dvd {T : PairingSide O} {z : Γ → T.Carrier} (hz : z ∈ crysCocycles T.ρ) :
      ∀ᶠ g in nearOne Γ, ∃ v : T.Carrier, z g = p ^ P.exponent • v :=
    eventually_eq_pow_smul T.inClass.isPotentiallyCrystalline hz P.exponent
  have h_smallB : ∀ᶠ g : Γ in nearOne Γ,
      P.scaledWittPairing e₃ x (inr g • S'.wittFst x' - S'.wittFst x') ∈ smallPart P.exponent :=
    TateTwist.eventually_map_smul_sub_mem_smallPart (fun y ↦ h_dvd (coboundary_mem y))
      (P.scaledWittPairing e₃ x) _
  have h_restrict {Q : Γ → Prop} (hQ : ∀ᶠ g in nearOne Γ, Q g) :
      ∀ᶠ h : k.subgroup in 𝓝 1, Q h :=
    continuousAt_subtypeVal ((nearOne_eq_nhds_one hj).ge hQ)
  -- Near `1` the cochain `P.correctedCochain e₃ x x' y` is small, so `κ` vanishes.
  filter_upwards [h_restrict (h_dvd (S.cocycleMap c).property),
    h_restrict (h_dvd (S'.cocycleMap c').property), h_restrict h_smallB,
    h_restrict (eventually_smul_sub_mem_smallPart y)] with h ⟨z, hz⟩ ⟨z', hz'⟩ hB_small hy'
  -- The cocycle terms are multiples of `p ^ m`, which kills the target of
  -- `P.scaledWittPairing e₃ x`.
  have h_f : P.correctedCochain e₃ x x' y (inr h.val) = inr h.val • y - y -
      P.scaledWittPairing e₃ x (inr h.val • S'.wittFst x' - S'.wittFst x') := by
    simp [correctedCochain, scaledWittPairing, wittFst_smul_of_projTrivial _ hx,
      wittFst_smul_of_projTrivial _ hx', smul_smul_frobGroup_comm, hz, hz',
      TateTwist.pow_smul_eq_zero, smul_sub, smul_wittPairing]
    abel
  have hf_small : P.correctedCochain e₃ x x' y (inr h.val) ∈ smallPart P.exponent := by
    simpa only [h_f] using sub_mem hy' hB_small
  have h_small : DiagTensor.mk 1 (κ h) ∈ smallPart P.exponent := by
    simpa using sub_mem hf_small (hκ h)
  exact TateTwist.eq_zero_of_mk_one_mem_smallPart h_small

/-- The pairing lemma. Let `x`, `w` lie over `p ^ e₁ • c` and `x'`, `w'` over `p ^ e₂ • c'`. Call a
move of one component safe if, with the other at rest, `p ^ e₃` times the pairing of the moved part
with the change of the other under each `g` in `Γ'` lies in the image of `W(𝔪^♭)`. Assume that the
moves by `h x' - x'`, `h` in `Γ'`, are safe with `x` at rest, and that four safe moves lead from
`(φ x, φ x')` by `w` and `w'` to `(x, x')` (`IsSafePath`). Then, for `e ≥ e₁ + e₂ + e₃` and any
topology on `Γ` for which `Γ → G_p` is an open embedding, the cup product of the cocycles
`S.cocycleMap c` and `p ^ e • S'.cocycleMap c'`, read in ℚ̄_p^×, is a coboundary. -/
lemma Pairing.IsScaledCupCoboundary.of_isSafePath {e₁ e₂ e₃ : ℕ} {c : S.paramLattice}
    {c' : S'.paramLattice}
    (x w : S.extensionLattice.Ambient) (x' w' : S'.extensionLattice.Ambient) (he : e₁ + e₂ + e₃ ≤ e)
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hw : S.projTrivial.wittMap w = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (hw' : S'.projTrivial.wittMap w' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_cocycles : ∀ h : k.galMonoid, P.IsSafeMoveSnd e₃ x (h • x' - x'))
    (h_path : P.IsSafePath e₃ (φ • x) w x (φ • x') w' x') :
    P.IsScaledCupCoboundary e c c' := by
  -- Solve `(φ - 1) y = B w (φ x' - w') + B x (w' - x')` for `B = P.scaledWittPairing e₃` and
  -- correct the natural cochain by `y` to get `f = P.correctedCochain e₃ x x' y`. The safe moves
  -- make `(φ - 1) (f g)` small, so `f g ≡ κ g ∈ ℤ/p^m(1)`, and on `k.subgroup` the cup product of
  -- `S.cocycleMap c` and `p ^ e • S'.cocycleMap c'` is a multiple of the coboundary of `κ`.
  -- By definition, the conclusion is about each topology on `Γ` with `Γ → G_p` an open embedding.
  intro (topΓ : TopologicalSpace Γ) (hj : IsOpenEmbedding Γ.overGp.toGp)
  obtain ⟨r, hr⟩ : p ^ (e₁ + e₂ + e₃) ∣ p ^ e := pow_dvd_pow p he
  obtain ⟨y, hy⟩ : ∃ y, P.scaledWittPairing e₃ w (S'.wittFst (φ • x' - w')) +
      P.scaledWittPairing e₃ x (S'.wittFst (w' - x')) = φ • y - y :=
    TateTwist.exists_eq_phi_smul_sub _
  -- As `(φ - 1) (f g)` is small, `f g` is a constant `1 ⊗ κ g` up to a small element.
  have h_const (g : k.subgroup) : ∃ t : QuotSpan ((p : ℤ_[p]) ^ P.exponent),
      P.correctedCochain e₃ x x' y (inr (g : Γ)) - DiagTensor.mk 1 t ∈ smallPart P.exponent :=
    TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem <|
      P.phi_smul_sub_mem_smallPart hx hw hx' hw' h_path y hy g
  choose κ hκ using h_const
  have h_coboundary (g h : k.subgroup) : P.modPairing ((S.cocycleMap c).val g)
    (S'.ρ g ((p ^ e • S'.cocycleMap c').val h)) =
      charRep _ χ g.val ((r • κ) h) - (r • κ) (g * h) + (r • κ) g := by
    simpa [smul_sub, -nsmul_eq_mul] using P.nsmul_modPairing_eq_coboundary hr hx hx' h_cocycles
      y κ hκ g h
  -- Near `1` the cochain `P.correctedCochain e₃ x x' y` is small, so `κ` vanishes.
  have hκ_near : ∀ᶠ h : k.subgroup in 𝓝 1, (r • κ) h = 0 :=
    (P.eventually_eq_zero_of_sub_mk_one_mem_smallPart hj hx hx' y κ hκ).mono fun h hh ↦ by
      simp [hh]
  exact P.isCupCoboundary_of_eq_coboundary hj (S.cocycleMap c) (p ^ e • S'.cocycleMap c') (r • κ)
    hκ_near h_coboundary

end New.Lift

end
