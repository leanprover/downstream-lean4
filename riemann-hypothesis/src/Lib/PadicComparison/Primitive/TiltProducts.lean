module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import Lib.PadicComparison.Completion
public import Lib.PadicComparison.Descent.TestCovers
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Partitions
import TauCeti.CategoryTheory.Limits.Types.Products
import TauCeti.RingTheory.Perfectoid.PreTilt.Pi

/-!
# Products of p-adic tests under tilting and period coefficients

A product of two `p`-adic tests is recognised by the map `x ↦ (f x, g x)` being bijective. This
file shows that tilting keeps such products, and that a functor isomorphic to the period
coefficient `c ↦ K ⊗ (S ⊗ W(R♭))^` has partitions.

## Main results

* `New.Variety.bijective_prod_tilt`: bijectivity of `x ↦ (f x, g x)`, which recognises a product,
  passes from the rings of `p`-adic tests to their tilts.
* `New.Variety.hasPartitions_periodAlg`: a functor `Ψ` with an isomorphism `θ` from the period
  coefficients `asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K` turns a product of two tests into a
  product (`CategoryTheory.HasPartitions`).
-/

@[expose] public section

noncomputable section

namespace New.Variety

open CategoryTheory PadicTest Equiv

/-!
## Products of p-adic tests under tilting and product-preserving functors

A product of two objects is recognised here by the map `x ↦ (f x, g x)` being bijective.
-/

section TiltProducts

open Limits Function

/-- If `x ↦ (f x, g x)` is bijective for linear maps `f : X ⟶ Y` and `g : X ⟶ Z`, then so is
`x ↦ (U.map f x, U.map g x)` for every functor `U` from modules to types that preserves the
product of `Y` and `Z`. -/
lemma _root_.Function.Bijective.map_prod {S : Type*} [Ring S] {X Y Z : ModuleCat S} {f : X ⟶ Y}
    {g : X ⟶ Z} (hfg : Bijective fun x : X ↦ (f x, g x)) (U : ModuleCat S ⥤ Type*)
    [PreservesLimit (pair Y Z) U] :
    Bijective fun x : U.obj X ↦ (U.map f x, U.map g x) :=
  U.bijective_pi_prod_map_of_bijective (F := forget (ModuleCat S)) hfg

/-- Tilting keeps the product of two tests: if maps of `p`-adic tests `f : c ⟶ d` and `g : c ⟶ d'`
present the ring of `c` as the product of the rings of `d` and `d'`, then the induced maps present
the tilt of `c`, read as an `O♭`-module (`asModules tilt`), as the product of the tilts of `d` and
`d'`. -/
lemma bijective_prod_tilt {p : ℕ} [ThePrime p] {c d d' : PadicTest} (f : c ⟶ d) (g : c ⟶ d')
    (hfg : Bijective fun x : c.ProdRing ↦ (f.toRingHom x, g.toRingHom x)) :
    Bijective fun x : (asModules tilt).obj c ↦
      ((asModules tilt).map f x, (asModules tilt).map g x) :=
  PreTilt.bijective_prod_map f.toRingHom g.toRingHom hfg

/-- Witt vectors of tilts keep the product of two `p`-adic tests: if maps `f : A ⟶ B₁` and
`g : A ⟶ B₂` present `A.ProdRing` as the product of `B₁.ProdRing` and `B₂.ProdRing`, then the
induced maps present `W(A♭)` as the product of `W(B₁♭)` and `W(B₂♭)`. -/
private lemma bijective_prod_witt {p : ℕ} [ThePrime p] {A B₁ B₂ : PadicTest}
    (f : A ⟶ B₁) (g : A ⟶ B₂)
    (hfg : Bijective fun x : A.ProdRing ↦ (f.toRingHom x, g.toRingHom x)) :
    Bijective fun x : (asModules (tilt ⋙ wittFunctor)).obj A ↦
      ((asModules (tilt ⋙ wittFunctor)).map f x, (asModules (tilt ⋙ wittFunctor)).map g x) := by
  -- Tilting keeps the product, and so do Witt vectors, which are sequences of coordinates.
  let e {R : Type} [CommRing R] : WittVector p R ≃ (ℕ → R) := mk WittVector.coeff (.mk p)
  exact ((arrowProdEquivProdArrow ℕ (fun _ ↦ tilt.obj B₁) (fun _ ↦ tilt.obj B₂)).trans
    (e.prodCongr e).symm).bijective.comp
    ((bijective_prod_tilt f g hfg).comp_left.comp (e (R := tilt.obj A)).bijective)

end TiltProducts

section PeriodPairs

open Algebra TensorProduct Period

variable (p : ℕ) (S : Type) [CommRing S]
  (K : Type _) [CommRing K] [Algebra S K] [ThePrime p] [Algebra Ainf S]
  {Ψ : PadicTest ⥤ ModuleCat K}

variable {p S}

/-- Whiskering a natural isomorphism `asModules (𝟭 (CommAlg S)) ⋙ Q ≅ asModules Q'` on the left
by `tilt ⋙ wittFunctor ⋙ algBaseChange S` and on the right by `tensorWith K K`, stated for
arbitrary functors `Q` and `Q'` in place of the two completions. -/
private noncomputable def whiskerCompletionIso {Q : ModuleCat S ⥤ ModuleCat S}
    {Q' : CommAlg S ⥤ CommAlg S} (ι : asModules (𝟭 (CommAlg S)) ⋙ Q ≅ asModules Q') :
    asModules (tilt ⋙ wittFunctor ⋙ algBaseChange S) ⋙ Q ⋙ tensorWith K K ≅
      asModules (tilt ⋙ wittFunctor ⋙ algBaseChange S ⋙ Q') ⋙ tensorWith K K :=
  (Functor.isoWhiskerRight ((tilt ⋙ wittFunctor ⋙ algBaseChange S).isoWhiskerLeft ι)
    (tensorWith K K) :)

/-- Let `Ψ` be isomorphic (by `θ`) to the period coefficient `c ↦ K ⊗ (S ⊗ W(R♭))^`. Then `Ψ` has
partitions: tests can be cut along idempotents, and `Ψ` sends a product of two tests to the
product of its values. -/
lemma hasPartitions_periodAlg (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) :
    HasPartitions ringFunctor (moduleCoeff Ψ) := by
  -- Witt vectors of tilts have partitions; pass through base change, completion, `θ` and `ulift`.
  have h_witt : HasPartitions ringFunctor
      (asModules (tilt ⋙ wittFunctor) ⋙ forget₂ (ModuleCat Ainf) AddCommGrpCat) :=
    ⟨exists_quotient, fun f g hfg ↦ bijective_prod_witt f g hfg⟩
  exact ((h_witt.of_moduleCat_comp (tensorWith S S)).of_moduleCat_comp_iso
    (moduleCompletion S p ⋙ tensorWith K K)
    (whiskerCompletionIso K (moduleCompletionIso S p) ≪≫ θ)).ulift

end PeriodPairs

end New.Variety

end
