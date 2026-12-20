/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lean.Attributes
public import Vir.Compiler.Interface.Classify.Error
import Lean.Compiler.LCNF.ToImpureType
import Vir.Compiler.InterfaceValidation

public section

open Lean

namespace Vir.Interface

structure JsInterfaceInfo where
  numParams : Nat
  constructor : Name
  parents : List Name
  label? : Option String := none
  replacement? : Option (Name × Name) := none
  deriving Inhabited

private partial def findViewReplacement? (env : Environment)
    (lookup : Name → Option JsInterfaceInfo) (pending : List Name) (visited : NameSet := {}) :
    Option (Name × Name) :=
  match pending with
  | [] => none
  | name :: rest =>
      if visited.contains name then
        findViewReplacement? env lookup rest visited
      else
        let visited := visited.insert name
        match lookup name with
        | none => findViewReplacement? env lookup rest visited
        | some info =>
            info.replacement? <|>
              (Lean.Compiler.getImplementedBy? env info.constructor).map (info.constructor, ·) <|>
              findViewReplacement? env lookup (info.parents ++ rest) visited

initialize jsInterfaceAttrExt :
    PersistentEnvExtension (Name × JsInterfaceInfo) (Name × JsInterfaceInfo)
      (List Name × NameMap JsInterfaceInfo) ←
  registerPersistentEnvExtension {
    name := `vir_js_interface
    mkInitial := pure ([], {})
    addImportedFn := fun _ => pure ([], {})
    addEntryFn := fun (names, infos) (name, info) => (name :: names, infos.insert name info)
    -- Seal replacements through local views before private constants can go out
    -- of scope. Imported ancestors are checked using their own metadata.
    exportEntriesFnEx := fun env (_, infos) =>
      .uniform <| (infos.foldl (init := #[]) fun entries name info =>
        entries.push (name, {
          info with replacement? := findViewReplacement? env infos.find? [name] }))
        |>.qsort (fun a b => Name.quickLt a.1 b.1)
  }

def jsInterfaceInfo? (env : Environment) (name : Name) : Option JsInterfaceInfo :=
  ParametricAttribute.getParamFromExt? jsInterfaceAttrExt false env name

/-- Check the current environment as well as replacements recorded by the defining module. -/
def jsInterfaceConstructorError? (env : Environment) (name : Name) :
    Option InterfaceClassifierError := do
  let (ctor, replacement) ← findViewReplacement? env (jsInterfaceInfo? env) [name]
  return .jsInterfaceConstructorReplacement ctor replacement

def jsInterfaceForType? (env : Environment) (type : Expr) : Option (Name × JsInterfaceInfo) := do
  let (name, args) := type.consumeMData.getAppFnArgs
  let info ← jsInterfaceInfo? env name
  guard (args.size == info.numParams)
  return (name, info)

/-- Check the compiled representation and the source fields independently.
The compiler can erase proofs, but arbitrary host handles cannot establish them.
Constructor parameters are erased. The sole stored field is either a raw handle
or a validated view, whose type arguments are themselves phantom. This also
admits standalone views of values such as JavaScript tokens and unions. -/
def validateJsInterfaceLayout (name : Name) : CoreM JsInterfaceInfo := withoutExporting do
  let env ← getEnv
  let some (.inductInfo info) := env.find? name
    | throwError "expected a structure with one constructor"
  let [ctor] := info.ctors
    | throwError "expected a structure with one constructor"
  let some structureInfo := getStructureInfo? env name
    | throwError "expected a non-recursive structure"
  if isClass env name then throwError "JavaScript interfaces cannot be typeclasses"
  if info.isRec then
    throwError "expected a non-recursive structure"
  let .sort level := info.type.getForallBody
    | throwError "JavaScript interfaces must be in Type 0"
  unless level.isEquiv (.succ .zero) do
    throwError "JavaScript interfaces must be in Type 0"
  if let some replacement := Lean.Compiler.getImplementedBy? env ctor then
    throwError ((InterfaceClassifierError.jsInterfaceConstructorReplacement ctor replacement).toMessageData)
  let layout ← Lean.Compiler.LCNF.getCtorLayout ctor
  unless layout.ctorInfo.size == 1 && layout.ctorInfo.usize == 0 &&
      layout.ctorInfo.ssize == 0 do
    throwError "expected exactly one runtime-relevant object field"
  let some trivial ← Lean.Compiler.LCNF.hasTrivialImpureStructure? name
    | throwError "the compiled structure must use its single field as its runtime representation"
  let some (.object ..) := layout.fieldInfo[trivial.fieldIdx]?
    | throwError "the compiled structure must use its object field as its runtime representation"
  let ctorInfo ← getConstInfoCtor ctor
  let parent? ← Meta.MetaM.run' <| Meta.forallTelescopeReducing ctorInfo.type fun binders _ => do
    let fields := binders[ctorInfo.numParams...*]
    for field in fields do
      if ← Meta.isProp (← Meta.inferType field) then
        throwError "Prop refinement fields are unsupported"
    let some field := fields.toArray[trivial.fieldIdx]?
      | throwError "the compiled structure field is missing from the constructor"
    let fieldType ← Vir.InterfaceValidation.reduceTypeAliases (fun head =>
      head == `Lean.Vir.JsHandle || (jsInterfaceInfo? env head).isSome) (← Meta.inferType field)
    if fieldType.isConstOf `Lean.Vir.JsHandle then
      return none
    let some (parent, _) := jsInterfaceForType? env fieldType
      | throwError "the runtime field must have type Lean.Vir.JsHandle or a registered @[vir_js_interface] type"
    return some parent
  -- Keep every declared parent name. Lean can flatten a diamond parent that
  -- acquires a view tag only after this structure has been registered.
  let parents := parent?.toList ++ structureInfo.parentInfo.toList.map (·.structName)
  if let some (ctor, replacement) := findViewReplacement? env (jsInterfaceInfo? env) parents then
    throwError ((InterfaceClassifierError.jsInterfaceConstructorReplacement ctor replacement).toMessageData)
  return { numParams := info.numParams, constructor := ctor, parents }

end Vir.Interface
