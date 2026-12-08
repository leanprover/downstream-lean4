/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean.Compiler.LCNF.ToImpureType
public import Vir.Compiler.Interface.Model
public import Vir.Compiler.Interface.Classify.Error
public import Vir.Compiler.InterfaceValidation
import Vir.Compiler.Interface.Classify.JsInterface

public section

open Lean

namespace Vir.Interface

open Lean.IR
open Vir.InterfaceValidation

def InterfaceEffect.ofEffectKind : Vir.InterfaceValidation.EffectKind → InterfaceEffect
  | .runtime => .runtime
  | .io => .io
  | .dom => .dom
  | .react => .react

def InterfaceEffect.ofStartupEffect : Vir.InterfaceValidation.StartupEffect → InterfaceEffect
  | .pure => .pure
  | .effect kind => .ofEffectKind kind

def effectHead? (name : Name) : Option InterfaceEffect :=
  Vir.InterfaceValidation.effectKind? name |>.map InterfaceEffect.ofEffectKind

private def primitiveInterfaceType? : Name → Option InterfaceType
  | `Unit => some .unit
  | `Nat => some .nat
  | `Int => some .int
  | `Bool => some .bool
  | `String => some .string
  | `Float => some .float
  | `Float32 => some .float32
  | `UInt8 => some .uint8
  | `UInt16 => some .uint16
  | `UInt32 => some .uint32
  | `UInt64 => some .uint64
  | `USize => some .usize
  | `ByteArray => some .byteArray
  | `Lean.Expr => some .expr
  | _ => none

def preserveInterfaceHead (env : Environment) (name : Name) : Bool :=
  if (effectHead? name).isSome || (primitiveInterfaceType? name).isSome ||
      (jsInterfaceInfo? env name).isSome then
    true
  else
    match name with
    | `Array
    | `List
    | `Option
    | `Prod
    | `Sum
    | `Except
    | `Lean.Vir.Js => true
    | _ => false

def simpleInterfaceType? (e : Lean.Expr) : Option InterfaceType :=
  e.consumeMData.constName?.bind primitiveInterfaceType?

def optParamType? (e : Lean.Expr) : Option Lean.Expr := do
  let (fn, args) := e.consumeMData.getAppFnArgs
  if fn == `optParam then
    args[0]?
  else
    none

def jsResourceMarker? (e : Lean.Expr) : Option (Name × String) := do
  let name ← e.consumeMData.constName?
  match name with
  | `Lean.Vir.Browser.CSSStyleDeclaration => some (name, "CSSStyleDeclaration")
  | `Lean.Vir.Browser.Element => some (name, "Element")
  | `Lean.Vir.Browser.DOMTokenList => some (name, "DOMTokenList")
  | `Lean.Vir.Browser.ElementCSSInlineStyle => some (name, "ElementCSSInlineStyle")
  | `Lean.Vir.Browser.Event => some (name, "Event")
  | `Lean.Vir.Browser.KeyboardEvent => some (name, "KeyboardEvent")
  | `Lean.Vir.Browser.EventListener => some (name, "EventListener")
  | `Lean.Vir.Browser.HTMLInputElement => some (name, "HTMLInputElement")
  | `Lean.Vir.Browser.HTMLCanvasElement => some (name, "HTMLCanvasElement")
  | `Lean.Vir.Browser.CanvasRenderingContext2D => some (name, "CanvasRenderingContext2D")
  | `Lean.Vir.Browser.TextMetrics => some (name, "TextMetrics")
  | `Lean.Vir.Browser.CanvasStyle => some (name, "CanvasStyle")
  | `Lean.Vir.Browser.Timeout => some (name, "Timeout")
  | `Lean.Vir.Browser.Interval => some (name, "Interval")
  | `Lean.Vir.Browser.AnimationFrame => some (name, "AnimationFrame")
  | `Lean.Vir.React.Root => some (name, "ReactRoot")
  | _ => none

/-- Inductive proofs have no runtime constructor representation, including Sort-polymorphic ones. -/
def isPropInductiveType (env : Environment) (e : Lean.Expr) : CoreM Bool := do
  match e.consumeMData.getAppFn with
  | .const name levels =>
      match env.find? name with
      | some (.inductInfo info) =>
          Meta.MetaM.run' <| Meta.forallTelescopeReducing
              (info.type.instantiateLevelParams info.levelParams levels) fun _ result => do
            return (← Meta.whnf result).isProp
      | _ => return false
  | _ => return false

def simpleEnumType? (env : Environment) (e : Lean.Expr) : CoreM (Option InterfaceType) := do
  if ← isPropInductiveType env e then return none
  return do
    let name <- e.consumeMData.constName?
    let .inductInfo info <- env.find? name | none
    if info.numParams != 0 || info.numIndices != 0 || info.isRec || info.ctors.isEmpty then
      none
    else
      let ctors := info.ctors.toArray
      let allNullary := ctors.all fun ctor =>
        match env.find? ctor with
        | some (.ctorInfo ctorInfo) => ctorInfo.induct == name && ctorInfo.numFields == 0
        | _ => false
      if allNullary then some (.simpleEnum name ctors) else none

partial def exprTypeLabel (e : Lean.Expr) : String :=
  match simpleInterfaceType? e with
  | some ty => ty.label
  | none =>
      let e := e.consumeMData
      let (fn, args) := e.getAppFnArgs
      match fn, Array.toList args with
      | `Array, [arg] => s!"Array {typeArgLabel arg}"
      | `List, [arg] => s!"List {typeArgLabel arg}"
      | `Option, [arg] => s!"Option {typeArgLabel arg}"
      | `Prod, [lhs, rhs] => s!"{exprTypeLabel lhs} × {exprTypeLabel rhs}"
      | _, [] =>
          if fn.isAnonymous then toString e else fn.toString
      | _, args =>
          if fn.isAnonymous then
            toString e
          else
            fn.toString ++ " " ++ " ".intercalate (args.map typeArgLabel)
where
  typeArgLabel (e : Lean.Expr) : String :=
    let label := exprTypeLabel e
    if label.contains ' ' || label.contains '×' then
      "(" ++ label ++ ")"
    else
      label

/-- Reduce transparent head aliases, lambda applications and lets of a JS view. -/
private partial def reduceJsViewHead (e : Lean.Expr) : CoreM Lean.Expr := do
  let e ← Vir.InterfaceValidation.reduceTypeAliases (fun _ => false) e
  let reduced := match e.getAppFn with
    | .letE _ _ value body _ => mkAppN (body.instantiate1 value) e.getAppArgs
    | .mdata _ body => mkAppN body e.getAppArgs
    | _ => e.headBeta
  if reduced == e then return e
  reduceJsViewHead reduced

/-- These views add only an absence sentinel to the same JavaScript value.
They inherit Promise admission, while `leanRef` identifies a direct JSL handle. -/
private partial def jsViewKind (e : Lean.Expr) : CoreM JsKind := do
  match e.consumeMData with
  | .app (.const `Lean.Vir.Js.Promise _) _ => return .promise
  | .const `Lean.Vir.Js.Any _ => return .any
  | .app (.const `Lean.Vir.Js.Nullable _) inner
  | .app (.const `Lean.Vir.Js.UndefinedOr _) inner =>
      jsViewKind (← reduceJsViewHead inner)
  | _ => return .value

def resourceInterfaceType? (env : Environment) (e : Lean.Expr) : CoreM (Option InterfaceType) := do
  let (fn, args) := e.consumeMData.getAppFnArgs
  match fn with
  | `Lean.Vir.Js =>
      if let some marker := args[0]? then
        let reduced ← reduceJsViewHead marker
        if reduced.getAppFn.isConstOf `Lean.Vir.LeanRef.Handle then
          return some (.resource `Lean.Vir.JSL "JSL" .leanRef)
        if let some (name, label) := jsResourceMarker? marker then
          return some (.resource name label .value)
      return some (.resource `Lean.Vir.Js "Js" .value)
  | _ =>
      let some (name, info) := jsInterfaceForType? env e | return none
      return some (.resource name (info.label?.getD (exprTypeLabel e)) (← jsViewKind e))

/-- Instantiate only syntactically present binders; do not reduce to expose more. -/
def instantiateForallPrefix? (type : Lean.Expr) (args : Array Lean.Expr) : Option Lean.Expr :=
  args.foldlM (init := type) fun type arg => do
    let .forallE _ _ body _ := type.consumeMData | none
    some (body.instantiate1 arg)

def fieldLayout? : Lean.Compiler.LCNF.CtorFieldInfo → Option FieldLayout
  | .object index _ => some (.object index)
  | .usize index => some (.usize index)
  | .scalar size offset _ => some (.scalar size offset)
  | .spilled .. | .erased | .void => none

def binderArgName (fallback : Nat) (name : Name) : String :=
  let candidate := name.toString
  if name.isAnonymous || candidate.startsWith "_" || candidate.contains '_' then
    s!"arg{fallback}"
  else
    candidate

/-- Instantiated constructor binders, including private and erased fields.
Consumers choose their own implicit/proof-field policy after this shared step. -/
structure ConstructorFieldType where
  name : Name
  type : Lean.Expr
  binderInfo : BinderInfo

/-- Read field types from the constructor, without private projection lookup or
reduction that could expose extra binders. Preserve owner/universe/parameter facts. -/
def instantiateConstructorFields (env : Environment) (type : Lean.Expr) (ctorName : Name) :
    Except InterfaceClassifierError (Array ConstructorFieldType) := do
  let type := type.consumeMData
  let some (.ctorInfo info) := env.find? ctorName
    | throw (.constructorMissingDeclaration ctorName)
  let owner := type.getAppFn.constName
  unless info.induct == owner do
    throw (.constructorOwnerMismatch ctorName owner info.induct)
  let ctorType := info.toConstantVal.instantiateTypeLevelParams type.getAppFn.constLevels!
  let some instantiated := instantiateForallPrefix? ctorType type.getAppArgs
    | throw (.constructorInvalidType ctorName info.type)
  let rec fields (type : Lean.Expr) (result : Array ConstructorFieldType) :=
    match type with
    | .mdata _ body => fields body result
    | .forallE name domain body binderInfo =>
        fields body (result.push {name, type := domain, binderInfo})
    | _ => result
  return fields instantiated #[]

def effectResultRaw? (e : Lean.Expr) : Option (InterfaceEffect × Lean.Expr) :=
  let e := e.consumeMData
  let (fn, args) := e.getAppFnArgs
  match effectHead? fn, Array.toList args with
  | some effect, [result] => some (effect, result)
  | _, _ => none

def isRuntimeErasedTypeBinder (domain : Lean.Expr) : Bool :=
  domain.consumeMData.isSort

end Vir.Interface
