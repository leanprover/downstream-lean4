module
import Qq.Macro

/-!
Check that unquoting respects the local context used by type inference and reduction.
-/

open Lean Meta Qq Qq.Impl

private abbrev asClass (T : Type) := T

run_meta do
  let inhabitedNat := mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)
  let (lctx, inst) ← withLetDecl `T (mkSort 1) inhabitedNat fun T =>
    withLocalDeclNoLocalInstanceUpdate `inst .instImplicit (mkApp (mkConst ``asClass) T) fun inst =>
      return (← getLCtx, inst)
  -- Recognizing the class requires unfolding T in the saved context.
  let insts ← determineLocalInstances lctx
  guard (insts.any fun i => i.fvar == inst && i.className == ``Inhabited)
