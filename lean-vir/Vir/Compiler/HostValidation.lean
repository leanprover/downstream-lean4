/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Compiler.HostMetadata
public import Vir.Compiler.Interface.Classify.Signature

public section

open Lean

namespace Vir.HostValidation

open Vir.HostMetadata
open Vir.Interface

/-- A semantic failure from JavaScript host-boundary policy. -/
public inductive HostImportBoundaryError where
  | unsupportedArgument (name : String) (type : InterfaceType)
  | unsupportedResult (type : InterfaceType)
  | invalidExplicitConversion (target : String)
  | invalidLeanReferenceIntrinsic (target : String)
  | invalidJsonSafeDecoderIntrinsic
  | unsupportedJsonSafeDecoderType (type : InterfaceType)
  deriving BEq, Repr

private def hostBoundaryKind : InterfaceType → String
  | .unit
  | .nat
  | .int
  | .bool
  | .string
  | .float
  | .float32
  | .uint8
  | .uint16
  | .uint32
  | .uint64
  | .usize
  | .byteArray
  | .floatArray
  | .json
  | .expr => "raw Lean type"
  | .simpleEnum .. => "enum"
  | .customInductive .. => "inductive"
  | .structure .. => "structure"
  | .libraryAdapter .. => "library-adapted Lean type"
  | .recursiveRef .. => "recursive type"
  | .array .. => "array"
  | .resource .. => "resource"
  | .function .. => "callback"
  | .leanObject => "opaque Lean object"

private def hostBoundaryTypeDiagnostic (type : InterfaceType) : String :=
  s!"{hostBoundaryKind type} `{type.label}` is not a JavaScript boundary type; \
    use `Unit`, `Bool`, `Float`, `Lean.Vir.Js ...`, `Lean.Vir.Js.Nullable ...`, top-level callback arguments, \
    or explicit conversion calls"

/-- Preserve a host-boundary policy failure for user-facing diagnostics. -/
public def HostImportBoundaryError.toMessageData : HostImportBoundaryError → Lean.MessageData
  | .unsupportedArgument name type =>
      m!"unsupported JavaScript import argument `{name}`: {hostBoundaryTypeDiagnostic type}"
  | .unsupportedResult type =>
      m!"unsupported JavaScript import result: {hostBoundaryTypeDiagnostic type}"
  | .invalidExplicitConversion target =>
      m!"declaration is marked with `@[vir_js_explicit_conversion]`, but `{target}` does not \
        convert between exactly one `Lean.Vir.Js ...` resource and one Lean value"
  | .invalidLeanReferenceIntrinsic target =>
      m!"reserved JavaScript target `{target}` requires an object-handle signature with `Lean.Vir.JSL` on the JavaScript side"
  | .invalidJsonSafeDecoderIntrinsic =>
      m!"reserved JavaScript target `js.jsonSafeV1.decode` requires a generated `Js.Any → RuntimeM (Except String α)` decoder"
  | .unsupportedJsonSafeDecoderType type =>
      m!"unsupported JSON-safe decoder domain: {type.label}"

/-- A semantic failure from host-import signature analysis or boundary policy. -/
public inductive HostImportValidationError where
  | signature (error : InterfaceClassifierError)
  | boundary (error : HostImportBoundaryError)
  deriving BEq, Repr

/-- Preserve a host-import validation failure for Lean's user-facing diagnostics. -/
public def HostImportValidationError.toMessageData : HostImportValidationError → Lean.MessageData
  | .signature error => m!"unsupported JavaScript import signature: {error.toMessageData}"
  | .boundary error => error.toMessageData

private def isJsResource : InterfaceType → Bool
  | .resource .. => true
  | _ => false

private def isLeanRefResource : InterfaceType → Bool
  | .resource _ _ .leanRef => true
  | _ => false

private def isLeanObjectHandle : InterfaceType → Bool
  | .leanObject => true
  | _ => false

private def isExplicitConversionResult : InterfaceType → Bool
  | .resource ..
  | .function ..
  | .leanObject => false
  | _ => true

private def isExplicitConversionArgument : InterfaceType → Bool
  | .resource ..
  | .leanObject => false
  | _ => true

private def isJsBoundaryValueType : InterfaceType → Bool
  | .unit | .bool | .float | .resource .. => true
  | _ => false

private def isJsBoundaryArgType : InterfaceType → Bool
  | .function args result _ =>
      args.all (fun arg => isJsBoundaryValueType arg.type) && isJsBoundaryValueType result
  | type => isJsBoundaryValueType type

/-- Making a JavaScript string can be pure, since strings have no identity. Lean may then
evaluate a constant once. Any other conversion is an effect. -/
private def isPureStringConversion (target : String) (signature : ClassifiedSignature) : Bool :=
  target == "js.string.literal" && signature.effect == .pure && signature.args.map (·.type) == #[.string] &&
    signature.result matches .resource `Lean.Vir.Js.String ..

private def isJsValueConversionSignature (target : String) (signature : ClassifiedSignature) : Bool :=
  if signature.effect != .runtime then
    isPureStringConversion target signature
  else
    match signature.args[0]? with
    | some arg =>
        signature.args.size == 1 &&
          ((isJsResource arg.type && isExplicitConversionResult signature.result) ||
            (isExplicitConversionArgument arg.type && isJsResource signature.result))
    | none => false

private def isLeanObjectHandleSignature
    (target : String) (signature : ClassifiedSignature) : Bool :=
  if signature.effect != .runtime then
    false
  else
    match target, signature.args[0]? with
    | "js.leanRef", some arg =>
        signature.args.size == 1 && isLeanObjectHandle arg.type &&
          isLeanRefResource signature.result
    | "js.leanRef.value", some arg =>
        signature.args.size == 1 && isLeanRefResource arg.type &&
          isLeanObjectHandle signature.result
    | _, _ => false

private def jsonSafeDecoderDomain (signature : ClassifiedSignature) : Option InterfaceType := do
  guard (signature.effect == .runtime && signature.args.size == 1)
  let .resource _ _ .any := (← signature.args[0]?).type | none
  let .customInductive name _ constructors := signature.result | none
  guard (name == ``Except && constructors.size == 2)
  let errorCtor ← constructors.find? (·.constructorName == ``Except.error)
  let okCtor ← constructors.find? (·.constructorName == ``Except.ok)
  guard (errorCtor.fields.size == 1 && okCtor.fields.size == 1)
  guard ((← errorCtor.fields[0]?).type == .string)
  return (← okCtor.fields[0]?).type

/-- Apply VIR's JavaScript host-boundary policy to a classified signature. -/
public def validateHostImportBoundary
    (marker : HostImportMarker) (target : String) (signature : ClassifiedSignature) :
    Except HostImportBoundaryError HostImportBoundary :=
  if target == "js.leanRef" || target == "js.leanRef.value" then
    if marker == .hostImport && isLeanObjectHandleSignature target signature then
      .ok .objectHandle
    else
      .error (.invalidLeanReferenceIntrinsic target)
  else if target == "js.jsonSafeV1.decode" then
    match marker, jsonSafeDecoderDomain signature with
    | .explicitConversion, some domain =>
        match domain.unsupportedJsonSafeDecoderType? with
        | some unsupported => .error (.unsupportedJsonSafeDecoderType unsupported)
        | none => .ok .explicitConversion
    | _, _ => .error .invalidJsonSafeDecoderIntrinsic
  else
    match marker with
    | .explicitConversion =>
        if isJsValueConversionSignature target signature then
          .ok .explicitConversion
        else
          .error (.invalidExplicitConversion target)
    | .hostImport =>
        match signature.args.findSome? fun arg =>
            if isJsBoundaryArgType arg.type then
              none
            else
              some (.unsupportedArgument arg.name arg.type) with
        | some error => .error error
        | none =>
            if isJsBoundaryValueType signature.result then
              .ok .hostResource
            else
              .error (.unsupportedResult signature.result)

/-- Analyze a host-import signature and validate its JavaScript boundary. -/
public def analyzeHostImport
    (marker : HostImportMarker) (target : String) (type : Lean.Expr) :
    CoreM (Except HostImportValidationError HostImportAnalysis) := do
  match ← classifyHostImportSignature type with
  | .error error => return .error (.signature error)
  | .ok signature =>
      match validateHostImportBoundary marker target signature with
      | .error error => return .error (.boundary error)
      | .ok boundary => return .ok { signature, boundary }

end Vir.HostValidation
