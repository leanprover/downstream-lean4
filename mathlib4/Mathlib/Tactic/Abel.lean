/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Kim Morrison
-/
module

public meta import Lean.Elab.Tactic.Config
public meta import Lean.Elab.Tactic.Conv.Simp
public meta import Lean.Meta.Sym.Arith.Module
public meta import Lean.Meta.Sym.Arith.Norm
public meta import Lean.Meta.Sym.Canon
public meta import Lean.Meta.Sym.Simp.Main
public meta import Mathlib.Tactic.Conv
public meta import Mathlib.Util.AtomM
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Hint
public import Mathlib.Tactic.TryThis
public import Mathlib.Util.AtLocation

/-!
# The `abel` tactic

Evaluate expressions in the language of additive, commutative monoids and groups.
-/

public section

-- TODO: assert_not_exists NonUnitalNonAssociativeSemiring
assert_not_exists IsOrderedMonoid TopologicalSpace PseudoMetricSpace

namespace Mathlib.Tactic.Abel

meta section

open Lean Elab Meta Tactic
open scoped Qq

initialize registerTraceClass `abel
initialize registerTraceClass `abel.detail

/-- Set this to `false` to disable warnings about the planned deprecation of the transparency
controls for `abel`. -/
register_option warn.abelTransparency : Bool := {
  defValue := true
  descr := "warn when transparency controls for 'abel' are used"
}

private def warnTransparency : TacticM Unit := do
  if warn.abelTransparency.get (← getOptions) then
    logWarning "The `!` variants of `abel` and the `red` configuration option for `abel_nf` will \
be deprecated soon. If you have a genuine use case for either feature, please write in the Zulip \
discussion: https://leanprover.zulipchat.com/#narrow/with/629213120.\n\
To disable this warning, use `set_option warn.abelTransparency false`."

/--
`abel` solves equations in the language of _additive_, commutative monoids and groups.

`abel` and its variants work as both tactics and conv tactics.

* `abel1` fails if the target is not an equality that is provable by the axioms of
  commutative monoids/groups.
* `abel_nf` rewrites all group expressions into a normal form.
  * `abel_nf at h` rewrites in a hypothesis.
  * `abel_nf (config := cfg)` allows for additional configuration:
    * `red`: the reducibility setting (overridden by `!`).
    * `zetaDelta`: if true, local `let` variables can be unfolded (overridden by `!`).
* `abel!`, `abel1!`, `abel_nf!` use default transparency to identify atoms
  and unfold local `let` variables.

The `!` variants and the `red` configuration option will be deprecated soon. If you have a genuine
use case for either feature, please write in the
[Zulip discussion](https://leanprover.zulipchat.com/#narrow/with/629213120). The warning can be
disabled with `set_option warn.abelTransparency false`.

Examples:

```
example [AddCommMonoid α] (a b : α) : a + (b + a) = a + a + b := by abel
example [AddCommGroup α] (a : α) : (3 : ℤ) • a = a + (2 : ℤ) • a := by abel
```
-/
syntax (name := abel) "abel" "!"? : tactic

/-- Configuration for `abel_nf`. -/
structure AbelNF.Config where
  /-- Unfold local let variables. -/
  zetaDelta := false
  /-- Transparency used to identify atoms. -/
  red := TransparencyMode.reducible

/-- Elaborate `abel_nf` configuration. -/
declare_config_elab elabAbelNFConfig AbelNF.Config

/-!
## Operators spelled differently from the canonical ones

`Sym.Arith` recognises `+`, `-`, negation, `•` by `ℕ` or `ℤ`, and `0` only when, after
`Sym.canon`, the operator is pointer-equal to the module's canonical one for the carrier of the
enclosing sum or equation. A lemma stated for a definitionally equal carrier (`VectorMeasure X ℝ`
in a sum over `SignedMeasure X`, a morphism type of `Cᵒᵖ` spelled through `Quiver.opposite`), or
an operator reached through another instance path, would otherwise make the subterm an opaque
atom, where the former Mathlib implementation matched operators up to definitional equality.

`respell` therefore replaces such an operator by the canonical one for the carrier its position
expects, once `isDefEq` (at default transparency) has checked that the two agree, so the
certificate for the respelled term still proves the original goal by defeq. Operators that already
match are recognised by pointer, so `isDefEq` runs only on a mismatch, and the common path costs one
traversal with a pointer comparison per operator.
-/

/-- The canonical operators over a carrier, as `Sym.Arith` builds them (`none` if unavailable). -/
private structure CanonOps where
  add? : Option Expr := none
  sub? : Option Expr := none
  neg? : Option Expr := none
  nsmul? : Option Expr := none
  zsmul? : Option Expr := none
  zero? : Option Expr := none
  zeroNum? : Option Expr := none

private structure RespellState where
  ops : PHashMap Sym.ExprPtr CanonOps := {}
  cache : PHashMap (Sym.ExprPtr × Option Sym.ExprPtr) Expr := {}

private abbrev RespellM := StateRefT RespellState Sym.SymM

/-- The canonical operators over `type`: the synthesized instance applied to the operator,
canonicalised and shared, as `Sym.Arith` does when it builds a module. -/
private def mkCanonOps (type : Expr) : Sym.SymM CanonOps := do
  if type.hasLooseBVars then return {}
  let some u ← getDecLevel? type | return {}
  let op (instType : Expr) (mk : Expr → Expr) : Sym.SymM (Option Expr) := do
    let some inst ← Sym.synthInstance? instType | return none
    return some (← Sym.shareCommon (← Sym.canon (mk inst)))
  let nat := mkConst ``Nat
  let int := mkConst ``Int
  let zero := mkRawNatLit 0
  let add? ← op (mkApp3 (mkConst ``HAdd [u, u, u]) type type type)
    (mkApp4 (mkConst ``HAdd.hAdd [u, u, u]) type type type)
  let sub? ← op (mkApp3 (mkConst ``HSub [u, u, u]) type type type)
    (mkApp4 (mkConst ``HSub.hSub [u, u, u]) type type type)
  let neg? ← op (mkApp (mkConst ``Neg [u]) type) (mkApp2 (mkConst ``Neg.neg [u]) type)
  let nsmul? ← op (mkApp3 (mkConst ``HSMul [0, u, u]) nat type type)
    (mkApp4 (mkConst ``HSMul.hSMul [0, u, u]) nat type type)
  let zsmul? ← op (mkApp3 (mkConst ``HSMul [0, u, u]) int type type)
    (mkApp4 (mkConst ``HSMul.hSMul [0, u, u]) int type type)
  let zero? ← op (mkApp (mkConst ``Zero [u]) type) (mkApp2 (mkConst ``Zero.zero [u]) type)
  let zeroNum? ← op (mkApp2 (mkConst ``OfNat [u]) type zero)
    (mkApp3 (mkConst ``OfNat.ofNat [u]) type zero)
  return { add?, sub?, neg?, nsmul?, zsmul?, zero?, zeroNum? }

private def getCanonOps (type : Expr) : RespellM CanonOps := do
  if let some ops := (← get).ops.find? (Sym.ExprPtr.mk type) then return ops
  let ops ← mkCanonOps type
  modify fun s => { s with ops := s.ops.insert (Sym.ExprPtr.mk type) ops }
  return ops

/-- `fn` if `f` is definitionally equal to the canonical operator `fn?`, and `f` otherwise. -/
private def respellFn (f : Expr) (fn? : Option Expr) : RespellM Expr := do
  let some fn := fn? | return f
  if Sym.isSameExpr f fn || f.hasLooseBVars then return f
  if ← withTransparency .default <| isDefEq f fn then return fn
  return f

mutual
/-- Replace the operators of `e` that are definitionally but not syntactically the canonical ones
for the carrier their position expects: `ctx?` for `e` itself, the type of an equation for its
sides, and the carrier of an operator for its operands. `e` must be canonicalised and shared. -/
private partial def respell (ctx? : Option Expr) (e : Expr) : RespellM Expr := do
  let key := (Sym.ExprPtr.mk e, ctx?.map Sym.ExprPtr.mk)
  if let some r := (← get).cache.find? key then return r
  let r ← respellCore ctx? e
  modify fun s => { s with cache := s.cache.insert key r }
  return r

private partial def respellCore (ctx? : Option Expr) (e : Expr) : RespellM Expr := do
  match e with
  | .mdata _ b => return e.updateMData! (← respell ctx? b)
  | .lam _ d b _ => return e.updateLambdaE! (← respell none d) (← respell none b)
  | .forallE _ d b _ => return e.updateForallE! (← respell none d) (← respell none b)
  | .letE _ t v b _ =>
    return e.updateLetE! (← respell none t) (← respell none v) (← respell none b)
  | .proj _ _ b => return e.updateProj! (← respell none b)
  | .app .. => respellApp ctx? e
  | _ => return e

private partial def respellApp (ctx? : Option Expr) (e : Expr) : RespellM Expr := do
  let args := e.getAppArgs
  let homo := args.size == 6 && Sym.isSameExpr args[0]! args[1]! &&
    Sym.isSameExpr args[0]! args[2]!
  if (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6) && homo then
    let type := ctx?.getD args[0]!
    let ops ← getCanonOps type
    let f ← respellFn e.appFn!.appFn! (if e.isAppOf ``HAdd.hAdd then ops.add? else ops.sub?)
    return mkApp2 f (← respell (some type) args[4]!) (← respell (some type) args[5]!)
  if e.isAppOfArity ``Neg.neg 3 then
    let type := ctx?.getD args[0]!
    let f ← respellFn e.appFn! (← getCanonOps type).neg?
    return mkApp f (← respell (some type) args[2]!)
  if e.isAppOfArity ``HSMul.hSMul 6 && Sym.isSameExpr args[1]! args[2]! &&
      (args[0]!.isConstOf ``Nat || args[0]!.isConstOf ``Int) then
    let type := ctx?.getD args[1]!
    let ops ← getCanonOps type
    let f ← respellFn e.appFn!.appFn! (if args[0]!.isConstOf ``Nat then ops.nsmul? else ops.zsmul?)
    return mkApp2 f (← respell none args[4]!) (← respell (some type) args[5]!)
  if let some type := ctx? then
    if e.isAppOfArity ``Zero.zero 2 then
      return ← respellFn e (← getCanonOps type).zero?
    if e.isAppOfArity ``OfNat.ofNat 3 && args[1]!.rawNatLit? == some 0 then
      return ← respellFn e (← getCanonOps type).zeroNum?
  if e.isAppOfArity ``Eq 3 && !args[0]!.hasLooseBVars then
    return mkApp3 e.appFn!.appFn!.appFn! args[0]! (← respell (some args[0]!) args[1]!)
      (← respell (some args[0]!) args[2]!)
  let f ← respell none e.getAppFn
  return mkAppN f (← args.mapM (respell none))
end

/-- Canonicalise and share `e`, respelling its operators as `respell` does. -/
private def prepare (e : Expr) : Sym.SymM Expr := do
  let e ← Sym.shareCommon (← Sym.canon e)
  let e' ← (respell none e).run' {}
  if Sym.isSameExpr e e' then return e
  Sym.shareCommon (← Sym.canon e')

/-- Normalize scalar arithmetic and additive expressions inside atoms. -/
private def simpAtom (cfg : AbelNF.Config) (s : IO.Ref AtomM.State) (e : Expr) :
    Sym.Simp.SimpM Sym.Simp.Result := do
  if !e.hasFVar && !e.hasMVar then
    let type ← inferType e
    if type.isConstOf ``Nat || type.isConstOf ``Int then
      return ← Sym.Arith.normalize? e (fun _ => pure .rfl)
  let e' ← Sym.shareCommon (← Sym.canon e)
  -- Revisit only the children: an unsupported operation is also an atom.
  let methods ← Sym.Simp.getMethods
  let methods := { methods with pre := fun x => do
      if Sym.isSameExpr x e' then pure .rfl else methods.pre x }
  let r ← withReader (fun (_ : Sym.Simp.MethodsRef) => methods.toMethodsRef) <| Sym.Simp.simp e'
  let (_, atom') ← AtomM.addAtom (r.getResultExpr e') { red := cfg.red } s
  let atom' ← Sym.shareCommon atom'
  match r with
  | .rfl done cd =>
    if e == atom' then return .rfl done cd
    return .step atom' (← mkEqRefl atom') (done := true) (contextDependent := cd)
  | .step _ proof _ cd => return .step atom' proof (done := true) (contextDependent := cd)

private def methods (cfg : AbelNF.Config) (s : IO.Ref AtomM.State) : Sym.Simp.Methods :=
  { pre := fun e => Sym.Arith.normalizeAdd? e (simpAtom cfg s)
    post := fun e => do
      let_expr Eq _ a b := e | return .rfl
      unless ← withTransparency .default <| isDefEq a b do return .rfl
      return .step (← Sym.getTrueExpr) (← mkAppM ``eq_self #[a]) (done := true) }

private def runSimp {β : Type} (cfg : AbelNF.Config) (s : IO.Ref AtomM.State)
    (action : Sym.Simp.SimpM β) : MetaM β :=
    withConfig ({ · with zetaDelta := cfg.zetaDelta }) <| withNewMCtxDepth do
  Sym.SymM.run do
    withReader (fun (ctx : Sym.Context) =>
        { ctx with config := { ctx.config with enforceUnfoldReducible := false } }) do
      Sym.Simp.SimpM.run' action (methods cfg s)

/-- Normalize maximal additive expressions and recurse into their atoms. -/
private def normalize (cfg : AbelNF.Config) (s : IO.Ref AtomM.State) (e : Expr) :
    MetaM Simp.Result := do
  let r ← runSimp cfg s do
    Sym.Simp.simp (← prepare e)
  match r with
  | .rfl .. => return { expr := e }
  | .step e' proof .. =>
    if ← withTransparency .default <| isDefEq e e' then return { expr := e }
    -- `proof` is about the respelled `e`, which is `e` up to defeq.
    return { expr := e', proof? := ← mkExpectedTypeHint proof (← mkEq e e') }

@[tactic_alt abel]
elab (name := abel1) "abel1" tk:"!"? : tactic => withMainContext do
  if tk.isSome then warnTransparency
  let type ← instantiateMVars (← getMainTarget)
  let target ← whnfR type
  unless target.isAppOfArity ``Eq 3 do
    throwError "`abel1` requires an equality goal"
  let cfg : AbelNF.Config :=
    if tk.isSome then { red := .default, zetaDelta := true } else { zetaDelta := true }
  let s ← IO.mkRef {}
  -- `proveAddEq?` requires a canonicalised, maximally shared input.
  let proof? ← runSimp cfg s do Sym.Arith.proveAddEq? (← prepare target) (simpAtom cfg s)
  -- `proveAddEq?` compares the normal forms syntactically. Failing that, compare them up to
  -- definitional equality, as `abel1` always has: normalize both sides as `abel_nf` does, whose
  -- `post` closes an equation between definitionally equal sides.
  let proof ← match proof? with
    | some proof => pure proof
    | none => do
      let r ← normalize cfg s target
      let some proof := r.proof? | throwError "`abel1` found that the two sides were not equal"
      unless r.expr.isTrue do throwError "`abel1` found that the two sides were not equal"
      mkOfEqTrue proof
  let proof ← Lean.Meta.mkAuxTheorem type proof (zetaDelta := true) (kind? := `_abel)
  closeMainGoal `abel1 proof

@[tactic_alt abel]
macro (name := abel1!) "abel1!" : tactic => `(tactic| abel1 !)

open Parser.Tactic

private def configSetsRed (cfg : Syntax) : Bool :=
  (getConfigItems cfg).any fun item ↦
    match item with
    | `(configItem| ($option:ident := $_)) => option.getId.eraseMacroScopes == `red
    | _ => false

@[tactic_alt abel]
elab (name := abelNF) "abel_nf" tk:"!"? cfgStx:optConfig loc:(location)? : tactic => do
  let mut cfg ← elabAbelNFConfig cfgStx
  if tk.isSome || configSetsRed cfgStx || cfg.red != .reducible then warnTransparency
  if tk.isSome then cfg := { cfg with red := .default, zetaDelta := true }
  let loc := (loc.map expandLocation).getD (.targets #[] true)
  let s ← IO.mkRef {}
  transformAtLocation (fun e => normalize cfg s e) "abel_nf" loc (ifUnchanged := .error) false

@[tactic_alt abel]
macro "abel_nf!" cfg:optConfig loc:(location)? : tactic =>
  `(tactic| abel_nf ! $cfg:optConfig $(loc)?)

@[inherit_doc abel]
syntax (name := abelNFConv) "abel_nf" "!"? optConfig : conv

/-- Elaborator for the `abel_nf` tactic. -/
@[tactic abelNFConv]
def elabAbelNFConv : Tactic := fun stx ↦ match stx with
  | `(conv| abel_nf $[!%$tk]? $cfgStx:optConfig) => withMainContext do
    let mut cfg ← elabAbelNFConfig cfgStx
    if tk.isSome || configSetsRed cfgStx || cfg.red != .reducible then warnTransparency
    if tk.isSome then cfg := { cfg with red := .default, zetaDelta := true }
    Conv.applySimpResult (← normalize cfg (← IO.mkRef {}) (← instantiateMVars (← Conv.getLhs)))
  | _ => Elab.throwUnsupportedSyntax

@[inherit_doc abel]
macro "abel_nf!" cfg:optConfig : conv => `(conv| abel_nf ! $cfg:optConfig)

macro_rules
  | `(tactic| abel !) => `(tactic| first | abel1! | try_this abel_nf!)
  | `(tactic| abel) => `(tactic| first | abel1 | try_this abel_nf)

@[tactic_alt abel]
macro "abel!" : tactic => `(tactic| abel !)

@[inherit_doc abel]
macro (name := abelConv) "abel" : conv =>
  `(conv| first | discharge => abel1 | try_this abel_nf)

@[inherit_doc abelConv] macro "abel!" : conv =>
  `(conv| first | discharge => abel1! | try_this abel_nf!)

end

end Mathlib.Tactic.Abel

/-!
We register `abel` with the `hint` tactic.
-/

register_hint 950 abel
