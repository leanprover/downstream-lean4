module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RingTheory.DiscreteValuationRing.KernelLength
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Span
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.RelationBound
import TauCeti.RingTheory.Valuation.AddValuation
public import Aesop.BuiltinRules
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
public import Lib.Speed

/-!
# Relations, relative lengths and Fitting ideals for Selmer group estimates

This file gives linear algebra for the Selmer group estimates. Conditions on a function `c : Γ → Bⁿ`
are written as relations: finitely supported matrix-valued `f` on `Γ` acting by `c ↦ ∑ γ, f γ • c γ`
(`New.relEval`). Sizes are lengths of modules in `ℕ∞`, and `addVal` is the valuation of a discrete
valuation ring, normalised to be 1 at a uniformiser. The zeroth Fitting ideal of a quotient is
controlled as relations are added.

## Main definitions and results

* `New.obeying R B`: the functions with values in `Bⁿ` killed by all relations in `R`. For
  `New.cocycleRelations ρ` these are the cocycles (`New.mem_obeying_cocycleRelations`).
* `New.relLength S T`: the length of `S / (S ⊓ T)`, with its monotonicity and additivity rules.
* `New.length_obeying_relationsOn_le`: the relations `New.relationsOn Z` of a finitely generated `Z`
  cut out a module of length at most `rank Z * length B`.
* `New.length_ker_le_addVal_det`, `New.exists_matrix_addVal_det_le_length`: lengths compared with
  valuations of determinants.
* `New.Lift.relLength_le_of_relations`: if `p ^ t L ≤ L'` and any `m + 1` elements of `L` killed by
  `p` modulo `L'` have a combination in `L'` with some coefficient `1`, the length of `L` modulo
  `L'` is at most `t m`.

## Relation to the literature

For fixed generators, the file proves one inclusion of base change for Fitting ideals
(Stacks Project, Tag 07ZA).
-/

@[expose] public section

noncomputable section

/-!
## Modules cut out by matrix relations, their lengths and determinants

The classes `New.DVR` and `New.PadicIntegerRing` describe the coefficient rings: a discrete
valuation ring, and the integer ring of a finite extension of `ℚ_ℓ`.
-/

namespace New

open Matrix Module Submodule LinearMap Finsupp LinearEquiv IsDiscreteValuationRing Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-- O is a discrete valuation ring (in particular a domain). -/
class DVR (O : Type*) [CommRing O] extends IsDomain O, IsDiscreteValuationRing O

/-- In a discrete valuation ring, a nonzero `a` divides the `v(a)`-th power of every nonunit.
Each factor contributes at least one to the valuation. -/
lemma dvd_pow_addVal_of_not_isUnit [IsDomain O] [IsDiscreteValuationRing O] {a b : O}
    (ha : a ≠ 0) (hb : ¬ IsUnit b) : a ∣ b ^ (addVal O a).toNat := by
  have h_b : (1 : ℕ∞) ≤ addVal O b :=
    Order.one_le_iff_ne_zero.mpr (mt addVal_eq_zero_iff.mp hb)
  rw [← addVal_le_iff_dvd, addVal_pow]
  simpa [nsmul_eq_mul, ENat.natCast_toNat (mt addVal_eq_top_iff.mp ha)] using
    nsmul_le_nsmul_right h_b (addVal O a).toNat

/-- The quotient ring O/aO. -/
abbrev QuotSpan (a : O) : Type _ := O ⧸ Ideal.span {a}

/-- O is a discrete valuation ring of characteristic 0, finite and free over ℤ_ℓ, with finite
quotients by nonzero ideals: the integer ring of a finite extension of ℚ_ℓ. -/
class PadicIntegerRing (O : Type*) (ℓ : outParam ℕ) [Fact ℓ.Prime]
    [CommRing O] extends Algebra ℤ_[ℓ] O, DVR O, CharZero O, Free ℤ_[ℓ] O, Module.Finite ℤ_[ℓ] O,
  Ring.HasFiniteQuotients O

instance [h : Ring.HasFiniteQuotients O] [NeZero a] : Finite (QuotSpan a) :=
  h.finiteQuotient (by simp [NeZero.ne])

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

/-- Evaluation of relations. A finitely supported function `f` from `Γ` to `n × n` matrices over
`O` is sent to the `O`-linear map `c ↦ ∑ γ, f γ • c γ` from functions `Γ → Bⁿ` to `Bⁿ`. The
dependence on `f` is linear over the matrix ring. -/
@[simp]
def relEval : (Γ →₀ Matrix n n O) →ₗ[Matrix n n O] (Γ → n → B) →ₗ[O] n → B :=
  (bilinearCombination (Matrix n n O) O).flip

/-- The submodule of the functions `c : Γ → Bⁿ` killed by every relation `f` in `R`, that is, with
`∑ γ, f γ • c γ = 0` in `Bⁿ`. -/
def obeying : Submodule O (Γ → n → B) := ⨅ f ∈ R, (relEval B f).ker

/-- The matrix-valued finitely supported function obtained from f by applying the ring
homomorphism e: O → O' to every matrix entry. -/
def mapRel (f : Γ →₀ Matrix n n O) : Γ →₀ Matrix n n O' := f.mapRange e.mapMatrix (by simp)

/-- The linear relations of Z: the finitely supported matrix-valued f on Γ with Σ_γ f(γ)z(γ) = 0
in O^n for all z in Z. -/
def relationsOn : Set (Γ →₀ Matrix n n O) := {f : Γ →₀ Matrix n n O | ∀ z ∈ Z, relEval O f z = 0}

/-- The length of S/(S ∩ T) as an A-module, for submodules S, T of M. -/
def relLength : ℕ∞ := length A (S ⧸ T.submoduleOf S)

/-- The length of `S` modulo `ker f` is the length of its image `S.map f`. -/
lemma relLength_ker : relLength S f.ker = length A (S.map f) := by
  rw [← f.range_domRestrict S]
  exact (f.domRestrict S).quotKerEquivRange.length_eq

/-- The relative length of a submodule quotient equals the length of its quotient image. -/
lemma relLength_eq_length_map_mkQ : relLength S T = length A (S.map T.mkQ) :=
  (TauCeti.length_map_mkQ S T).symm

/-- The length of `S` modulo `T'.comap f` equals the length of `S.map f` modulo `T'`. -/
lemma relLength_comap : relLength S (Submodule.comap f T') = relLength (S.map f) T' := by
  rw [← T'.ker_mkQ, ← f.ker_comp, relLength_ker, map_comp, relLength_ker]

/-- The length of `S` modulo an intersection is at most the sum of its lengths modulo each of the
finitely many submodules intersected. -/
lemma relLength_iInf_le (T : m → Submodule A M) :
    relLength S (⨅ i : m, T i) ≤ ∑ i : m, relLength S (T i) := by
  -- `S ⧸ ⨅ i, T i` embeds in the product of the `S ⧸ T i`.
  let π : S →ₗ[A] ∀ i : m, S ⧸ (T i).submoduleOf S := pi fun i ↦ mkQ _
  have h_ker : (⨅ i : m, T i).submoduleOf S = ker π := by
    rw [ker_pi, submoduleOf, Submodule.comap_iInf]
    exact iInf_congr fun i ↦ (ker_mkQ _).symm
  calc relLength S (⨅ i : m, T i) ≤ length A (∀ i : m, S ⧸ (T i).submoduleOf S) :=
      length_le_of_injective _ (ker_eq_bot.1 (ker_liftQ_eq_bot' _ π h_ker))
    _ = ∑ i : m, relLength S (T i) := by simp [relLength, length_pi_of_fintype]

/-- The length of `S` is the sum of its length modulo `T` and the length of `S ⊓ T`. -/
lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  rw [relLength, ← (T.submoduleOfEquivInf S).length_eq, add_comm]
  exact (length_eq_add_of_exact (T.submoduleOf S).subtype (T.submoduleOf S).mkQ
    (Submodule.subtype_injective _) (mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)).symm

/-- If `L` has length at most `m` modulo `L'` and `L'` has length at most `n` modulo `L''`, then
`L` has length at most `m + n` modulo `L''`. -/
lemma Lift.relLength_trans {L L' L'' : Submodule A M} {m n : ℕ}
    (h_left : relLength L L' ≤ m) (h_right : relLength L' L'' ≤ n) :
    relLength L L'' ≤ ↑(m + n) := by
  calc relLength L L'' ≤ relLength L' L'' + relLength L L' := by
        rw [relLength_eq_length_map_mkQ L L'', relLength_eq_length_map_mkQ L' L'']
        exact TauCeti.length_map_mkQ_le_add_length_quotient L L' L''
    _ ≤ ↑(m + n) := by simpa [Nat.cast_add, add_comm] using add_le_add h_right h_left

/-- The length of `S` is the sum of the lengths of its image under `f` and the kernel of `f` on
`S`. -/
lemma length_map_add_length_inf_ker :
    length A (S.map f) + length A ↥(S ⊓ f.ker) = length A S := by
  rw [← relLength_ker S f, relLength_add_length_inf]

/-- The relative length of the bottom submodule `⊥` equals the absolute module length. -/
@[simp]
lemma relLength_bot : relLength S ⊥ = length A S := by rw [← ker_id, relLength_ker, S.map_id]

variable {R B S T Z}

/-- Any multiple `p` of `a` annihilates `QuotSpan a` (`p • b = 0`). -/
lemma smul_quot_eq_zero_of_dvd (h_dvd : a ∣ p) (b : QuotSpan a) : p • b = 0 := by
  simp [Algebra.smul_def, (Ideal.Quotient.eq_zero_iff_dvd a p).2 h_dvd]

lemma Selmer.nsmul_quot_eq_zero {ℓ M : ℕ} (h_dvd : a ∣ (ℓ : O) ^ M) :
    ∀ x : QuotSpan a, ℓ ^ M • x = 0 :=
  mod_cast smul_quot_eq_zero_of_dvd h_dvd

/-- A natural-number power annihilating the quotient also annihilates every vector in it. -/
lemma Selmer.nsmul_pi_quot_eq_zero {ℓ M : ℕ} {ι : Type*} (h_dvd : a ∣ (ℓ : O) ^ M)
    (x : ι → QuotSpan a) : ℓ ^ M • x = 0 :=
  funext fun i ↦ nsmul_quot_eq_zero h_dvd (x i)

lemma relEval_apply (f : Γ →₀ Matrix n n O) (c : Γ → n → B) :
    relEval B f c = f.sum fun (γ : Γ) (x : Matrix n n O) ↦ x • c γ :=
  rfl

lemma mem_obeying : c ∈ obeying R B ↔ ∀ f ∈ R, relEval B f c = 0 := by simp [obeying]

/-- A linear map `φ` applied coordinatewise to `c : Γ → Bⁿ` gives a function killed by all the
relations in `R` if and only if `φ` kills each coordinate of `∑ γ, f γ • c γ` for `f ∈ R`. -/
lemma comp_mem_obeying_iff :
    (fun (g : Γ) (i : n) ↦ φ (c g i)) ∈ obeying R B' ↔
      ∀ f ∈ R, ∀ i : n, φ (relEval B f c i) = 0 := by
  simp [obeying, linearCombination, sum, funext_iff]

/-- Injective coefficient maps preserve and reflect the linear relations satisfied by a function. -/
lemma comp_mem_obeying_iff_of_injective (hφ : Function.Injective φ) :
    (fun (g : Γ) (i : n) ↦ φ (c g i)) ∈ obeying R B' ↔ c ∈ obeying R B := by
  simp only [comp_mem_obeying_iff, mem_obeying (c := c), map_eq_zero_iff φ hφ, funext_iff,
    Pi.zero_apply]

/-- The reduction modulo `a` of a function `z ∈ Z` is killed by all linear relations of `Z`. -/
lemma mkQ_mem_obeying_relationsOn (z : Γ → n → O) (hz : z ∈ Z) :
    (fun (g : Γ) (i : n) ↦ (Ideal.span {a}).mkQ (z g i)) ∈
      obeying (relationsOn Z) (QuotSpan a) :=
  (comp_mem_obeying_iff _).2 fun f hf i ↦ by rw [hf z hz, Pi.zero_apply, map_zero]

/-- The set of matrix-valued relations, one for each pair (g, h), expressing the cocycle
identity c(gh) = c(g) + ρ(g)c(h). -/
def cocycleRelations [Mul Γ] (ρ : Γ → Matrix n n O) : Set (Γ →₀ Matrix n n O) :=
  {f : Γ →₀ Matrix n n O | ∃ g h : Γ, f = .single (g * h) 1 - .single g 1 - .single h (ρ g)}

/-- A function `c : Γ → Bⁿ` is killed by the cocycle relations of `ρ` if and only if it satisfies
the cocycle identity `c (g * h) = c g + ρ g • c h`. -/
lemma mem_obeying_cocycleRelations [Mul Γ] {ρ : Γ → Matrix n n O} :
    c ∈ obeying (cocycleRelations ρ) B ↔ ∀ g h : Γ, c (g * h) = c g + ρ g • c h := by
  simp only [mem_obeying, cocycleRelations, Set.mem_ofPred_eq, forall_exists_index]
  refine ⟨fun h g k ↦ by simpa [sub_eq_iff_eq_add'] using h _ g k rfl, ?_⟩
  rintro h f g k rfl
  simp [h g k]

/-! ### Maps and monotonicity of relative lengths -/

/-- If a linear map `f` maps `S` into `S'` and every point of `S` mapped into `T'` lies in `T`,
then the length of `S` modulo `T` is at most that of `S'` modulo `T'`. -/
lemma relLength_le_of_mapsTo (h_maps : ∀ x ∈ S, f x ∈ S') (h_back : ∀ x ∈ S, f x ∈ T' → x ∈ T) :
    relLength S T ≤ relLength S' T' := by
  -- `S ⧸ f⁻¹ T'` surjects onto `S ⧸ T` and injects into `S' ⧸ T'`.
  let K : Submodule A S := (T'.submoduleOf S').comap (f.restrict h_maps)
  have hK : K ≤ T.submoduleOf S := fun x ↦ h_back x x.property
  calc relLength S T ≤ length A (S ⧸ K) := TauCeti.length_quotient_anti hK
    _ ≤ relLength S' T' :=
      length_le_of_injective (mapQ K (T'.submoduleOf S') (f.restrict h_maps) le_rfl)
        (by simp [K, ← ker_eq_bot, ker_mapQ])

lemma relLength_mono {S' T' : Submodule A M} (hS : S ≤ S') (hT : T' ≤ T) :
    relLength S T ≤ relLength S' T' :=
  relLength_le_of_mapsTo .id (fun _ hx ↦ hS hx) fun _ _ hx ↦ hT hx

/-- To compare lengths modulo two submodules, it suffices to compare their intersections
with the source. -/
lemma relLength_anti_right_of_inf_le {U : Submodule A M} (h : S ⊓ U ≤ T) :
    relLength S T ≤ relLength S U :=
  relLength_le_of_mapsTo LinearMap.id (fun _ hx ↦ hx) fun _ hx hu ↦ h ⟨hx, hu⟩

@[simp]
lemma relLength_eq_zero : relLength S T = 0 ↔ S ≤ T := by simp [relLength, length_quotient]

lemma length_mono (h_le : S ≤ T) : length A S ≤ length A T := by
  grw [length_submodule, length_submodule, h_le]

/-- A submodule contained in the image of `S` under a linear map has length at most that of `S`. -/
lemma length_le_of_le_map (S : Submodule A M) (h_le : T' ≤ Submodule.map f S) :
    length A T' ≤ length A S :=
  (length_mono h_le).trans (length_le_of_surjective _ (f.submoduleMap_surjective S))

variable [DVR O]

/-! ### Length bounds over a discrete valuation ring -/

/-- Let `O` be a discrete valuation ring, `n` a finite type, `B` an `O`-module and `Z` a
finitely generated `O`-module of functions `Γ → Oⁿ`. A relation on `Z` is a finitely supported
family `f` of `n × n` matrices over `O` with `∑ γ, f γ * z γ = 0` for all `z ∈ Z`. The functions
`c : Γ → Bⁿ` with `∑ γ, f γ • c γ = 0` for every such relation form a submodule of length at most
`finrank O Z * length O B`. -/
lemma length_obeying_relationsOn_le [Module.Finite O Z] :
    length O (obeying (relationsOn Z) B) ≤ finrank O Z * length O B := by
  obtain h_empty | h_nonempty := isEmpty_or_nonempty n
  · have : Subsingleton (Γ → n → B) := inferInstance
    simp [Module.length_eq_zero]
  -- Fix an index `i`, and let `φ f` be the linear form `z ↦ relEval O f z i` on `Z`. A function
  -- `c` killed by the relations of `Z` gives the map `f ↦ relEval B f c i`, which factors through
  -- the quotient by `φ.ker` and determines `c`. That quotient embeds in the dual of `Z`, so it is
  -- free of rank at most that of `Z`.
  obtain ⟨i⟩ := h_nonempty
  let φ : (Γ →₀ Matrix n n O) →ₗ[O] Z →ₗ[O] O :=
    (((relEval (Γ := Γ) (O := O) (n := n) O).restrictScalars O).compr₂ (proj i)).compl₂ Z.subtype
  let ev : (((Γ →₀ Matrix n n O) ⧸ φ.ker) →ₗ[O] B) →ₗ[O] Γ → n → B :=
    LinearMap.pi fun g ↦ LinearMap.pi fun j ↦ applyₗ (φ.ker.mkQ (.single g (.single i j 1)))
  have h_image : obeying (relationsOn Z) B ≤ .map ev ⊤ := fun c hc ↦ by
    let ψ : (Γ →₀ Matrix n n O) →ₗ[O] B :=
      proj i ∘ₗ ((relEval (Γ := Γ) (O := O) (n := n) B).flip c).restrictScalars O
    have h_ker : φ.ker ≤ ψ.ker := fun f hf ↦ by
      -- Row `i` of `f`, with the other rows set to zero, is a relation on `Z`.
      have h_rel : Matrix.single i i (1 : O) • f ∈ relationsOn Z := fun z hz ↦ by
        simpa [φ] using LinearMap.congr_fun hf ⟨z, hz⟩
      simpa [ψ] using mem_obeying.1 hc _ h_rel
    exact ⟨φ.ker.liftQ ψ h_ker, mem_top, by simp [ev, ψ, Matrix.single, funext_iff]⟩
  let b : Basis (Fin (finrank O φ.range)) O ((Γ →₀ Matrix n n O) ⧸ φ.ker) :=
    (finBasis O φ.range).map φ.quotKerEquivRange.symm
  calc length O (obeying (relationsOn Z) B)
    _ ≤ length O (((Γ →₀ Matrix n n O) ⧸ φ.ker) →ₗ[O] B) :=
      (length_le_of_le_map ev ⊤ h_image).trans_eq length_top
    _ = length O (Fin (finrank O φ.range) → B) := (b.constr O).length_eq.symm
    _ = finrank O φ.range * length O B := by simp
    _ ≤ finrank O Z * length O B := by grw [φ.range.finrank_le, finrank_linearMap_self]

@[simp]
lemma length_quot_span_eq_addVal : length O (QuotSpan a) = addVal O a := Ring.ord_eq_addVal a

lemma addVal_prod (f : m → O) : addVal O (∏ i : m, f i) = ∑ i : m, addVal O (f i) :=
  AddValuation.map_prod _ _ f

/-- For a square matrix M over a discrete valuation ring O and p in O, the kernel of M acting on
(O/p)^n (the endomorphism `M • 1`) has O-length at most the valuation of det M, normalised so that a
uniformiser has valuation 1. -/
lemma length_ker_le_addVal_det (M : Matrix n n O) (p : O) :
    length O (ker (M • 1 : End O (n → QuotSpan p))) ≤ addVal O M.det := by
  have h_ker : ker (M • 1 : End O (n → QuotSpan p)) = M.ker (QuotSpan p) := by
    ext w
    simp [Matrix.mem_ker, funext_iff]
  rw [h_ker]
  exact M.length_ker_le_addVal_det p

/-- Over a discrete valuation ring `O`, let the combined linear readings `f` of `V` in `O/p`
be injective. If `n i` kills reading `i`, the length of `V` is at most the valuation of
`∏ i, n i`. -/
lemma OddPart.length_le_of_detecting_maps {V : Type*} [AddCommGroup V] [Module O V] {n : m → ℕ}
    (f : V →ₗ[O] (m → QuotSpan p)) (detect : Function.Injective f)
    (ann : ∀ x i, n i • f x i = 0) : length O V ≤ addVal O (∏ i, n i : ℕ) := by
  classical
  let D : Matrix m m O := diagonal fun i ↦ n i
  let W := ker (D • 1 : End O (m → QuotSpan p))
  -- The readings embed `V` in the kernel `W` of the diagonal matrix of the `n i`.
  have h_mem (x : V) : f x ∈ W := by
    simpa [D, W, funext_iff, diagonal, Nat.cast_smul_eq_nsmul] using ann x
  calc
    length O V ≤ length O W :=
      length_le_of_injective (f.codRestrict W h_mem)
        (fun _ _ h_eq ↦ detect (congrArg Subtype.val h_eq))
    _ ≤ addVal O D.det := length_ker_le_addVal_det D p
    _ = _ := by simp [D]

/-- Let `O` be a discrete valuation ring, `B ≅ O/p` a cyclic `O`-module and `Z` an `O`-module of
functions from `Γ` to `B`. If `n i • z (q i) = 0` for all `z ∈ Z`, and only `0` vanishes at all
the finitely many points `q i`, then the length of `Z` is at most the valuation of `∏ n i`. -/
lemma OddPart.length_le_of_detecting_points {n : m → ℕ} {q : m → Γ} {Z : Submodule O (Γ → B)}
    (e : B ≃ₗ[O] QuotSpan p) (h_kill : ∀ z ∈ Z, ∀ i : m, n i • z (q i) = 0)
    (h_detect : ∀ z ∈ Z, (∀ i : m, z (q i) = 0) → z = 0) :
    length O Z ≤ addVal O (∏ i : m, n i : ℕ) := by
  let f : Z →ₗ[O] (m → QuotSpan p) :=
    (LinearMap.pi (fun i ↦ e.toLinearMap ∘ₗ LinearMap.proj (R := O) (q i))).comp Z.subtype
  apply length_le_of_detecting_maps f
  · apply (injective_iff_map_eq_zero f).2
    intro z hz
    apply Subtype.ext
    exact h_detect z z.property fun i ↦ e.injective (by simpa [f] using congrFun hz i)
  · intro z i
    simpa [f] using congrArg e (h_kill z z.property i)

/-- Let O be a discrete valuation ring and aO^n ⊆ L ⊆ O^n, a ≠ 0. There are a square matrix M with
rows in L and a submodule S of (O/a)^n whose annihilator in O^n is exactly L, with the valuation of
det M at most the length of S.

It is a consequence of the theorem on elementary divisors. -/
lemma exists_matrix_addVal_det_le_length (L : Submodule O (n → O)) (ha : a ≠ 0)
    (h_smul : ∀ v : n → O, a • v ∈ L) :
    ∃ M : Matrix n n O, ∃ S : Submodule O (n → QuotSpan a),
      -- (a) the rows of `M` lie in `L`
      (∀ i : n, M i ∈ L) ∧
      -- (b) `L` is the orthogonal of `S`
      (∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : n, v j • w j = 0) ∧
      -- (c) the determinant bound
      addVal O (det M) ≤ length O S := by
  -- `L` is free of full rank, so it is the column span of a matrix `M`, and `N * M = a • 1` for
  -- some `N`. Take the matrix `Mᵀ`, and for `S` the image of `Nᵀ` on `n → O ⧸ a`.
  let g : (n → O) →ₗ[O] L := (lsmul O _ a).codRestrict L h_smul
  have hg : Function.Injective g := (lsmul_injective ha).codRestrict h_smul
  let b : (n → O) ≃ₗ[O] L :=
    ofFinrankEq _ _ (L.finrank_le.antisymm' (g.finrank_le_finrank_of_injective hg))
  obtain ⟨M, N, rfl, hNM⟩ : ∃ M N : Matrix n n O, L = M.toLin'.range ∧ N * M = a • 1 := by
    refine ⟨(L.subtype ∘ₗ b).toMatrix', (b.symm ∘ₗ g).toMatrix', by simp [LinearMap.range_comp],
      ext_iff_mulVec.2 fun v ↦ ?_⟩
    -- `g` is multiplication by `a`, with values in `L`.
    have hgb : g (b v : n → O) = a • b v := rfl
    simpa [← mulVecLin_apply, symm_apply_eq] using hgb
  have hN : N.det ≠ 0 := fun h_zero ↦ by simpa [h_zero, ha, eq_comm] using congrArg det hNM
  let Nt : End O (n → QuotSpan a) := Nᵀ • 1
  have h_pair (v : n → O) (x : n → QuotSpan a) :
      ∑ j, v j • Nt x j = ∑ i, (N *ᵥ v) i • x i := by
    simpa [Nt, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm] using
      Finset.sum_comm
  have h_orth (v : n → O) : v ∈ M.toLin'.range ↔
      ∀ w ∈ Submodule.map Nt ⊤, ∑ j : n, v j • w j = 0 := by
    constructor
    · -- For `v = M *ᵥ t` we get `N *ᵥ v = a • t`, which pairs to zero modulo `a`.
      rintro ⟨t, rfl⟩ _ ⟨x, -, rfl⟩
      simp [h_pair, hNM, smul_mulVec, smul_quot_eq_zero_of_dvd]
    · -- Conversely `a` divides `N *ᵥ v`, say `N *ᵥ v = a • t = N *ᵥ M *ᵥ t`, and `N` is injective.
      intro hv
      have h_dvd : ∀ i : n, a ∣ (N *ᵥ v) i := fun i ↦ by
        have h_sum : ∑ j, (N *ᵥ v) j • (Pi.single i 1 : n → QuotSpan a) j = 0 :=
          (h_pair v _).symm.trans (hv _ (Submodule.mem_map_of_mem mem_top))
        simpa [← Ideal.Quotient.eq_zero_iff_dvd, Algebra.smul_def, Pi.single_apply] using h_sum
      choose t ht using h_dvd
      have h_eq : N *ᵥ (M *ᵥ t) = N *ᵥ v := by simp [funext_iff, ht, hNM, smul_mulVec]
      exact ⟨t, mulVec_injective_of_det_ne_zero hN h_eq⟩
  -- Split the length of `n → O ⧸ a` into image and kernel of `Nᵀ`, then cancel the valuation
  -- of `det N`, which is finite.
  have h_add : addVal O (det Mᵀ) + addVal O N.det ≤
      length O (Submodule.map Nt ⊤) + addVal O N.det :=
    calc addVal O (det Mᵀ) + addVal O N.det = addVal O (det (N * M)) := by simp [add_comm]
      _ = length O (⊤ : Submodule O (n → QuotSpan a)) := by simp [hNM]
      _ = relLength ⊤ Nt.ker + length O ↥(⊤ ⊓ Nt.ker) := (relLength_add_length_inf ⊤ Nt.ker).symm
      _ ≤ length O (Submodule.map Nt ⊤) + addVal O N.det := by
        grw [relLength_ker, length_mono inf_le_right, length_ker_le_addVal_det, det_transpose]
  have h_rows (i : n) : Mᵀ i ∈ M.toLin'.range := ⟨Pi.single i 1, M.mulVec_single_one i⟩
  have h_val : addVal O N.det ≠ ⊤ := mt addVal_eq_top_iff.1 hN
  exact ⟨Mᵀ, Submodule.map Nt ⊤, h_rows, h_orth, (ENat.add_le_add_iff_right h_val).1 h_add⟩

end New

/-!
## Relative lengths of p-adic integer modules

Lemmas on `New.relLength L L'`, the length of `L / (L ⊓ L')` ("the length of `L` modulo `L'`"), for
`ℤ_p`-submodules `L`, `L'`, `L''` of a module `V`, where `p` is a prime natural number (not the
`p : O` used above) and `m`, `n` are natural numbers.
-/

section RelativeLength

namespace New.Lift

variable {p : ℕ}
  {V : Type*} [Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V]
  {L L' : Submodule ℤ_[p] V} {m : ℕ}

/-- Suppose `p ^ t L ≤ L'`, and that any `m + 1` elements `x j` of `L` with `p x j ∈ L'` have a
combination `∑ a j • x j` in `L'` with some coefficient `a j = 1`. Then `L / (L ⊓ L')` has length
at most `t m`. -/
lemma relLength_le_of_relations (t : ℕ) (h_kill : ∀ x ∈ L, p ^ t • x ∈ L')
    (h_rel : ∀ x : Fin (m + 1) → V,
      (∀ j : Fin (m + 1), x j ∈ L ∧ (p : ℤ_[p]) • x j ∈ L') →
      ∃ (a : Fin (m + 1) → ℤ_[p]) (j : Fin (m + 1)), a j = 1 ∧ ∑ i : Fin (m + 1), a i • x i ∈ L') :
    relLength L L' ≤ ↑(t * m) := by
  have : (Ideal.span {(p : ℤ_[p])}).IsMaximal := PadicInt.prime_p.isMaximal_span_singleton
  refine TauCeti.length_quotient_comap_subtype_le_mul_of_pow_smul_mem (ϖ := (p : ℤ_[p]))
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact h_kill x hx
  · obtain ⟨a, j, haj, h_sum⟩ := h_rel x hx
    exact ⟨a, j, haj ▸ Ideal.IsPrime.one_notMem inferInstance, h_sum⟩

end New.Lift

end RelativeLength

namespace New.Selmer

/-! ## Ribet cocycles satisfying matrix relations -/

section RibetCocycles

open Matrix LinearMap Module Submodule Finsupp Ideal

open scoped Pointwise

variable {O X G σ d : Type*} [CommRing O] [Monoid G] [Fintype σ] [DecidableEq σ] [Fintype d]
  [DecidableEq d] (u : X → G →* Matrix σ σ O) (ρ : G →* Matrix d d O)

/-- The cocycles `c : G → B ^ d` for `ρ`, with values in any `O`-module `B`, that obey the linear
relations among the families `(u x g - 1)_x`: for finitely supported `θ : G → O`, if
`∑ θ g • (u x g - 1) = 0` for all `x`, then `∑ θ g • c g = 0`. -/
def ribetCocyclesIn (B : Type*) [AddCommGroup B] [Module O B] : Submodule O (G → d → B) :=
  let relations := LinearMap.ker (linearCombination O (fun (g : G) (x : X) ↦ u x g - 1))
  let Z := obeying (cocycleRelations ρ) B ⊓
    ⨅ θ ∈ relations, LinearMap.ker ((bilinearCombination O O).flip θ)
  -- Keep membership definitionally equal to the cocycle and relation conditions.
  Z.copy {c | c ∈ obeying (cocycleRelations ρ) B ∧
    ∀ θ ∈ relations, linearCombination O c θ = 0} (by ext c; simp [Z, LinearMap.mem_ker])

/-- The cocycles `c : G → (O / a) ^ d` for `ρ` that obey the linear relations among the families
`(u x g - 1)_x`: the case `B = O / a` of `ribetCocyclesIn`. -/
abbrev ribetCocycles (a : O) : Submodule O (G → d → QuotSpan a) :=
  ribetCocyclesIn u ρ (QuotSpan a)

variable {u ρ} in
lemma mem_ribetCocycles {a : O} {c : G → d → QuotSpan a} :
    c ∈ ribetCocycles u ρ a ↔
      (∀ g h : G, c (g * h) = c g + ρ g • c h) ∧
      ∀ θ : G →₀ O,
        linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0 :=
  and_congr_left' mem_obeying_cocycleRelations

end RibetCocycles

/-!
## The Fitting ideal of a quotient under added relations

The zeroth Fitting ideal `New.Selmer.fittingIdeal N` of a quotient `R^ι / N`, defined by
determinants of square matrices with rows in `N`, and how it changes when `N` grows.
-/

section FittingIdeal

open Matrix Submodule Function

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (N : Submodule R (ι → R))

/-- The ideal of R generated by the determinants of square matrices with all rows in N ⊆ R^ι:
the zeroth Fitting ideal of R^ι modulo N. -/
def fittingIdeal : Ideal R := Ideal.span (det '' {B : Matrix ι ι R | ∀ i : ι, B i ∈ N})

variable {N}

/-- Adding the relations `I • ⊤` to `N` changes the zeroth Fitting ideal only modulo `I`: for every
ideal `I`, the Fitting ideal of `N ⊔ I • ⊤` is contained in `fittingIdeal N ⊔ I`.

This is one inclusion of the base change property of Fitting ideals along `R → R ⧸ I`, stated
inside `R`. -/
@[stacks 07ZA "(3), a special case"]
lemma fittingIdeal.sup_smul_top_le {I : Ideal R} :
    fittingIdeal (N ⊔ I • ⊤) ≤ fittingIdeal N ⊔ I :=
  (Submodule.minorsIdeal_card_eq_span_det _).symm.trans_le <|
    (Submodule.minorsIdeal_sup_smul_top_le N I (Fintype.card ι)).trans_eq
      (congrArg (· ⊔ I) (Submodule.minorsIdeal_card_eq_span_det N))

end FittingIdeal

/-!
## Linear forms modulo p

Let `O` be a discrete valuation ring, `Φ : O^n → R^ι` an `O`-linear map and `N ≤ R^ι` a submodule
with `Φ (p • O^n) ⊆ N`, `p ≠ 0`. The quotient `O^n / Φ⁻¹ N` is studied through its linear forms with
values in `O / p`.
-/

section FittingDuality

open Submodule Module IsDiscreteValuationRing

variable {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
  (Φ : (n → O) →ₗ[O] ι → R) (z : G → n → O) (N : Submodule R (ι → R)) (p : O)

/-- The module of the functions `g ↦ Ψ (z g)` on `G`, where `Ψ : O^n → O / p` runs over the
`O`-linear maps that vanish on `Φ⁻¹ N`. The values are taken in `Unit → O / p`, vectors of
length one, as for cocycles of a representation of rank one. -/
noncomputable def formsMod : Submodule O (G → Unit → QuotSpan p) :=
  (((N.restrictScalars O).comap Φ).compatibleMaps ⊥).map
    (LinearMap.pi fun g ↦ LinearMap.applyₗ (z g))

omit [DVR O] in
variable {Φ z N p} in
/-- A function lies in `formsMod Φ z N p` if and only if it is `Ψ ∘ z` for an `O`-linear map
`Ψ : O^n → O / p` that vanishes on every `v` with `Φ v ∈ N`. -/
lemma mem_formsMod {f : G → Unit → QuotSpan p} :
    f ∈ formsMod Φ z N p ↔
      ∃ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p,
        (∀ ⦃v : n → O⦄, Φ v ∈ N → Ψ v = 0) ∧ Ψ ∘ z = f :=
  Iff.rfl

variable {Φ N p}

/-- Duality. Let `p ≠ 0` with `Φ (p • O^n) ⊆ N`. If every `O`-linear map `Ψ : O^n → O / p` (with
values written in `Unit → O / p`) vanishing on `Φ⁻¹ N` vanishes at `v`, then `Φ v ∈ N`. -/
lemma mem_of_forall_form_eq_zero (hp : p ≠ 0) (hN : ∀ v : n → O, Φ (p • v) ∈ N)
    {v : n → O}
    (h_kill : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, (∀ ⦃u : n → O⦄, Φ u ∈ N → Ψ u = 0) → Ψ v = 0) :
    Φ v ∈ N := by
  let L := (N.restrictScalars O).comap Φ
  have hL : IsTorsionBy O ((n → O) ⧸ L) p := (isTorsionBy_quotient_iff _ _).2 hN
  -- A nonzero class in the quotient is detected by a form with values in O/(p).
  by_contra hv
  have hne : L.mkQ v ≠ 0 := by rwa [ne_eq, mkQ_apply, Quotient.mk_eq_zero]
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_linearMap_quotient_span_singleton_apply_ne_zero hp hL hne
  have hψL : ∀ ⦃u⦄, Φ u ∈ N → (ψ.comp L.mkQ) u = 0 := fun u hu ↦ by
    rw [LinearMap.comp_apply, mkQ_apply, (Quotient.mk_eq_zero L).2 hu, map_zero]
  exact hψ (congrFun (h_kill (.pi fun _ ↦ ψ.comp L.mkQ) fun _ hu ↦ funext fun _ ↦ hψL hu) ())

end FittingDuality

end New.Selmer

end
