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

run_meta do
  let nat := mkConst ``Nat
  let quotedNat := mkApp (mkConst ``Quoted) (toExpr nat)
  withLocalDeclD `x quotedNat fun x => do
    let fn (v : Expr) := mkLambda `_ .default nat v
    guard ((← inferType (fn x)) == (← mkArrow nat quotedNat))
    let (_, s) ← unquoteLCtx.run { mayPostpone := false }
    let y ← (unquoteExpr x).run' s
    let infer : QuoteM Expr := withUnquotedLCtx do inferType (fn y)
    let inner ← infer.run s
    unless inner == (← mkArrow nat nat) do
      throwError "expected Nat → Nat after unquoting, got {inner}"
    guard (x != y)
    guard ((← quoteExpr y s) == x)
    guard ((← inferType (fn x)) == (← mkArrow nat quotedNat))
