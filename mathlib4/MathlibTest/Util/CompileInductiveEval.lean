import Mathlib.Data.Fin.Fin2
import Mathlib.Util.CompileInductive

/-! The `@[csimp]` lemmas registered by `compile_inductive%` are neither `partial` nor `unsafe`,
and the compiled recursors run. -/

compile_inductive% Fin2

open Lean in
/-- info: no partial or unsafe csimp lemmas -/
#guard_msgs in
#eval show MetaM Unit from do
  for (_, e) in (Compiler.CSimp.ext.getState (← getEnv)).map.toList do
    let ci ← getConstInfo e.thmName
    if ci.isUnsafe || ci.isPartial then
      throwError "{e.thmName} is partial or unsafe"
  logInfo "no partial or unsafe csimp lemmas"

def Fin2.toNat' {n} (i : Fin2 n) : Nat := Fin2.rec (motive := fun _ _ => Nat) 0 (fun _ ih => ih + 1) i

/-- info: 2 -/
#guard_msgs in
#eval (Fin2.fs (Fin2.fs (Fin2.fz : Fin2 3))).toNat'

def List.length' (l : List Nat) : Nat := List.rec 0 (fun _ _ ih => ih + 1) l

/-- info: 3 -/
#guard_msgs in
#eval [1, 2, 3].length'

def optionRecTest (x : Option Nat) : Nat := Option.rec 7 (· + 1) x

/-- info: (7, 4) -/
#guard_msgs in
#eval (optionRecTest none, optionRecTest (some 3))
