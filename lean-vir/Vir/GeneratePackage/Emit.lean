/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Std.Data.HashMap
public import Vir.GeneratePackage.Manifest.Encode
public import Vir.Package.Format
public import Vir.Package.IRTags
meta import Lean.Elab.Term

public section

open Lean

namespace Vir.GeneratePackage

open Lean.IR

structure EmitState where
  bytes : ByteArray := ByteArray.empty
  stringIds : Std.HashMap String Nat := {}
  strings : Array String := #[]
  nameIds : Std.HashMap Name Nat := {}
  names : Array Name := #[]

abbrev EmitM := StateT EmitState (Except String)

def maxU32 : Nat := 4294967295
private def maxU64 : Nat := 18446744073709551615

structure PackageSection where
  kind : Nat
  bytes : ByteArray

def withEmitContext (context : String) (action : EmitM α) : EmitM α :=
  fun bytes =>
    match action.run bytes with
    | .ok result => .ok result
    | .error err => .error s!"{context}: {err}"

def emitU8 (value : Nat) : EmitM Unit :=
  modify fun state => { state with bytes := state.bytes.push (UInt8.ofNat value) }

def emitBool (value : Bool) : EmitM Unit :=
  emitU8 (if value then 1 else 0)

private def emitFixedU32 (value : Nat) : EmitM Unit := do
  if value > maxU32 then
    throw s!"package format stores this field as u32, but got {value}"
  emitU8 (value % 256)
  emitU8 ((value / 256) % 256)
  emitU8 ((value / 65536) % 256)
  emitU8 ((value / 16777216) % 256)

private partial def emitULEB (value : Nat) : EmitM Unit := do
  if value < 128 then emitU8 value
  else
    emitU8 (value % 128 + 128)
    emitULEB (value / 128)

private def emitIndex (value : Nat) : EmitM Unit := do
  if value > maxU32 then
    throw s!"package format stores this field as ULEB128 u32, but got {value}"
  emitULEB value

def emitBytes (chunk : ByteArray) : EmitM Unit :=
  modify fun state => { state with bytes := state.bytes.append chunk }

private def takeSectionBytes (action : EmitM Unit) : EmitM ByteArray := do
  let outer ← modifyGet fun state => (state.bytes, { state with bytes := ByteArray.empty })
  action
  modifyGet fun state => (state.bytes, { state with bytes := outer })

private def emitRawString (length : Nat → EmitM Unit) (value : String) : EmitM Unit := do
  let bytes := value.toUTF8
  length bytes.size
  emitBytes bytes

private def internString (value : String) : EmitM Nat :=
  modifyGet fun state =>
    match state.stringIds[value]? with
    | some index => (index, state)
    | none =>
      let index := state.strings.size
      (index, { state with
        stringIds := state.stringIds.insert value index
        strings := state.strings.push value })

def emitString (value : String) : EmitM Unit := do
  emitIndex (← internString value)

private def emitNatValue (value : Nat) : EmitM Unit := do
  if value < maxU64 then
    emitULEB (value + 1)
  else
    emitU8 0
    emitString (toString value)

/--
The non-cryptographic checksum detects corruption of the manifest bytes, not
agreement with the other sections. The runtime checks the independently stored
export/host-import fields separately; neither check authenticates executable IR.
-/
private def manifestChecksum (value : String) : UInt64 :=
  value.toUTF8.foldl
    (fun hash byte => (hash ^^^ byte.toUInt64) * 1099511628211)
    14695981039346656037

private def emitU64 (value : UInt64) : EmitM Unit := do
  emitFixedU32 (value &&& 0xffffffff).toNat
  emitFixedU32 (value >>> 32).toNat

private partial def internName (name : Name) : EmitM Nat := do
  if name.isAnonymous then return PackageIRTags.nameAnonymous
  if let some index := (← get).nameIds[name]? then return index
  -- Append the prefix before its child, so the reader can build a Name in one pass.
  discard <| internName name.getPrefix
  modifyGet fun state =>
    let index := state.names.size + 1
    (index, { state with
      nameIds := state.nameIds.insert name index
      names := state.names.push name })

def emitName (name : Name) : EmitM Unit := do
  emitIndex (← internName name)

private def emitNameNode : Name → EmitM Unit
  | .str parent part => do
    emitU8 PackageIRTags.nameString
    emitName parent
    emitString part
  | .num parent part => do
    emitU8 PackageIRTags.nameNumeral
    emitName parent
    emitNatValue part
  | .anonymous => throw "anonymous name is implicit in the package name table"

def emitType : IRType -> EmitM Unit
  | .float => emitU8 PackageIRTags.irTypeFloat
  | .uint8 => emitU8 PackageIRTags.irTypeUInt8
  | .uint16 => emitU8 PackageIRTags.irTypeUInt16
  | .uint32 => emitU8 PackageIRTags.irTypeUInt32
  | .uint64 => emitU8 PackageIRTags.irTypeUInt64
  | .usize => emitU8 PackageIRTags.irTypeUSize
  | .erased => emitU8 PackageIRTags.irTypeErased
  | .object => emitU8 PackageIRTags.irTypeObject
  | .tobject => emitU8 PackageIRTags.irTypeTObject
  | .float32 => emitU8 PackageIRTags.irTypeFloat32
  | .struct .. => throw "unsupported IR type: struct values are not encoded by the demo package yet"
  | .union .. => throw "unsupported IR type: union values are not encoded by the demo package yet"
  | .tagged => emitU8 PackageIRTags.irTypeTagged
  | .void => emitU8 PackageIRTags.irTypeVoid

def emitArray (items : Array α) (emitItem : α -> EmitM Unit) : EmitM Unit := do
  emitIndex items.size
  items.forM emitItem

def emitArg : Arg -> EmitM Unit
  | .var id => emitU8 PackageIRTags.argVar *> emitIndex id.idx
  | .erased => emitU8 PackageIRTags.argErased

private def emitLitFloat (bits : UInt64) : EmitM Unit :=
  emitU8 PackageIRTags.litFloat *> emitU64 bits

private def emitLitFloat32 (bits : UInt32) : EmitM Unit :=
  emitU8 PackageIRTags.litFloat32 *> emitFixedU32 bits.toNat

local elab "vir_emit_float_lit% " lit:term : term <= expectedType? => do
  let env ← Lean.getEnv
  let hasFloat := env.contains `Lean.IR.LitVal.float
  let hasFloat32 := env.contains `Lean.IR.LitVal.float32
  if hasFloat != hasFloat32 then
    throwError "unexpected partial Lean.IR.LitVal float literal support"
  let stx ←
    if hasFloat then
      let floatCtor := Lean.mkIdent `Lean.IR.LitVal.float
      let float32Ctor := Lean.mkIdent `Lean.IR.LitVal.float32
      `(if let $floatCtor bits := $lit then
          emitLitFloat bits
        else if let $float32Ctor bits := $lit then
          emitLitFloat32 bits
        else
          throw "unsupported IR literal in the VIR package format")
    else
      `(let _ := $lit
        throw "unsupported IR literal in the VIR package format")
  Lean.Elab.Term.elabTerm stx expectedType?

def emitLit (lit : LitVal) : EmitM Unit := do
  -- Keep the package format explicit about supported literals without making
  -- this match exhaustive as Lean adds new LitVal constructors.
  if let .num value := lit then
    emitU8 PackageIRTags.litNum *> emitNatValue value
  else if let .str value := lit then
    emitU8 PackageIRTags.litString *> emitString value
  else
    vir_emit_float_lit% lit

def emitCtorInfo (info : CtorInfo) : EmitM Unit := do
  emitName info.name
  emitIndex info.cidx
  emitIndex info.size
  emitIndex info.usize
  emitIndex info.ssize

partial def emitExpr : IR.Expr -> EmitM Unit
  | .ctor info args => emitU8 PackageIRTags.exprCtor *> emitCtorInfo info *> emitArray args emitArg
  | .reset n x => emitU8 PackageIRTags.exprReset *> emitIndex n *> emitIndex x.idx
  | .reuse x info updtHeader args => do
      emitU8 PackageIRTags.exprReuse; emitIndex x.idx; emitCtorInfo info; emitBool updtHeader; emitArray args emitArg
  | .proj i x => emitU8 PackageIRTags.exprProj *> emitIndex i *> emitIndex x.idx
  | .uproj i x => emitU8 PackageIRTags.exprUProj *> emitIndex i *> emitIndex x.idx
  | .sproj i offset x => emitU8 PackageIRTags.exprSProj *> emitIndex i *> emitIndex offset *> emitIndex x.idx
  | .fap f args .. => emitU8 PackageIRTags.exprFap *> emitName f *> emitArray args emitArg
  | .pap f args .. => emitU8 PackageIRTags.exprPap *> emitName f *> emitArray args emitArg
  | .ap x args => emitU8 PackageIRTags.exprAp *> emitIndex x.idx *> emitArray args emitArg
  | .box ty x => emitU8 PackageIRTags.exprBox *> emitType ty *> emitIndex x.idx
  | .unbox x => emitU8 PackageIRTags.exprUnbox *> emitIndex x.idx
  | .lit value => emitU8 PackageIRTags.exprLit *> emitLit value
  | .isShared x => emitU8 PackageIRTags.exprIsShared *> emitIndex x.idx

partial def emitAlt : Alt -> EmitM Unit
  | .ctor info body => emitU8 PackageIRTags.altCtor *> emitCtorInfo info *> emitBody body
  | .default body => emitU8 PackageIRTags.altDefault *> emitBody body
where
  emitParam (p : Param) : EmitM Unit := do
    emitIndex p.x.idx
    emitBool p.borrow
    emitType p.ty

  emitBody : FnBody -> EmitM Unit
    | .vdecl x ty expr cont => do
        emitU8 PackageIRTags.bodyVDecl; emitIndex x.idx; emitType ty; emitExpr expr; emitBody cont
    | .jdecl jp params body cont => do
        emitU8 PackageIRTags.bodyJDecl; emitIndex jp.idx; emitArray params emitParam; emitBody body; emitBody cont
    | .set x i arg cont => do
        emitU8 PackageIRTags.bodySet; emitIndex x.idx; emitIndex i; emitArg arg; emitBody cont
    | .setTag x cidx cont => do
        emitU8 PackageIRTags.bodySetTag; emitIndex x.idx; emitIndex cidx; emitBody cont
    | .uset x i y cont => do
        emitU8 PackageIRTags.bodyUSet; emitIndex x.idx; emitIndex i; emitIndex y.idx; emitBody cont
    | .sset x i offset y ty cont => do
        emitU8 PackageIRTags.bodySSet; emitIndex x.idx; emitIndex i; emitIndex offset; emitIndex y.idx; emitType ty; emitBody cont
    | .inc x n maybeScalar persistent cont => do
        emitU8 PackageIRTags.bodyInc; emitIndex x.idx; emitIndex n; emitBool maybeScalar; emitBool persistent; emitBody cont
    | .dec x n maybeScalar persistent cont => do
        emitU8 PackageIRTags.bodyDec; emitIndex x.idx; emitIndex n; emitBool maybeScalar; emitBool persistent; emitBody cont
    | .del x cont => do
        emitU8 PackageIRTags.bodyDel; emitIndex x.idx; emitBody cont
    | .case tid x ty alts => do
        emitU8 PackageIRTags.bodyCase; emitName tid; emitIndex x.idx; emitType ty; emitArray alts emitAlt
    | .ret arg => emitU8 PackageIRTags.bodyRet *> emitArg arg
    | .jmp jp args => emitU8 PackageIRTags.bodyJmp *> emitIndex jp.idx *> emitArray args emitArg
    | .unreachable => emitU8 PackageIRTags.bodyUnreachable

def emitParam (p : Param) : EmitM Unit :=
  emitAlt.emitParam p

def emitBody (body : FnBody) : EmitM Unit :=
  emitAlt.emitBody body

def emitEntryHeader (name : Name) : EmitM Unit := do
  emitName name
  match boxedBaseName? name with
  | some base => emitBool true *> emitName base
  | none => emitBool false

private def emitDeclPayload (tag : Nat) (action : EmitM Unit) : EmitM Unit := do
  emitU8 tag
  let payload ← takeSectionBytes action
  emitIndex payload.size
  emitBytes payload

def emitDeclEntry (loaded : LoadedDecl) : EmitM Unit := do
  withEmitContext s!"while encoding declaration `{loaded.decl.name}` from `{loaded.source}`" do
    emitEntryHeader loaded.decl.name
    match loaded.decl with
    | .fdecl _ params resultType body _ =>
      emitDeclPayload PackageIRTags.declFun do
        emitArray params emitParam
        emitType resultType
        emitBody body
    | .extern _ params resultType _ =>
      emitDeclPayload PackageIRTags.declExtern do
        emitArray params emitParam
        emitType resultType

def emitExternEntry (ext : NativeExtern) : EmitM Unit := do
  withEmitContext s!"while encoding native extern `{ext.name}` mapped to `{ext.symbol}`" do
    emitEntryHeader ext.name
    emitDeclPayload PackageIRTags.declExtern do
      emitArray ext.params emitParam
      emitType ext.resultType

/-- Application ABI. Tag 1 is Lean's `IO`, which only module initializers use. -/
private def emitCallEffect (effect : Vir.Interface.InterfaceEffect) : EmitM Unit :=
  match effect with
  | .pure => emitU8 0
  | .runtime | .dom | .react => emitU8 2

def emitHostImport (entry : HostImport) : EmitM Unit := do
  withEmitContext s!"while encoding JavaScript import `{entry.name}` mapped to `{entry.target}`" do
    emitName entry.name
    emitString entry.target
    emitIndex entry.arity
    emitIndex entry.erasedPrefixArgs
    emitCallEffect entry.effect

def emitInterfaceExportSummary (entry : InterfaceExport) : EmitM Unit := do
  withEmitContext s!"while encoding interface export call summary `{entry.entry}`" do
    emitName entry.entry
    emitCallEffect entry.effect
    emitIndex entry.args.size
    emitBool (interfaceNeedsBoxedCallBoundary entry.args entry.result)

def emitInitGlobal (entry : InitGlobal) : EmitM Unit := do
  withEmitContext s!"while encoding initializer global `{entry.name}`" do
    emitName entry.name
    emitName entry.initName

private def emitPackageSectionDirectory (sections : Array PackageSection) : EmitM Unit := do
  emitFixedU32 sections.size
  let payloadStart := (← get).bytes.size + sections.size * 12
  discard <| sections.foldlM (init := payloadStart) fun offset pkgSection => do
    emitFixedU32 pkgSection.kind
    emitFixedU32 offset
    emitFixedU32 pkgSection.bytes.size
    return offset + pkgSection.bytes.size

private def packageSections (closure : Closure) (manifest : InterfaceManifest) : EmitM (Array PackageSection) := do
  let decls ← takeSectionBytes do
    closure.decls.forM emitDeclEntry
    closure.externs.forM emitExternEntry
  let initGlobals ← takeSectionBytes do
    emitArray closure.initGlobals emitInitGlobal
  let hostImports ← takeSectionBytes do
    emitArray manifest.hostImports emitHostImport
  let exportSummaries ← takeSectionBytes do
    emitArray (manifest.exports ++ manifest.codecOperations) emitInterfaceExportSummary
  let interfaceManifestJson := manifest.toJson
  let interfaceManifest ← takeSectionBytes do
    emitU64 (manifestChecksum interfaceManifestJson)
    emitRawString emitFixedU32 interfaceManifestJson
  let names ← takeSectionBytes do
    emitArray (← get).names emitNameNode
  let strings ← takeSectionBytes do
    emitArray (← get).strings (emitRawString emitIndex)
  return #[
    { kind := packageSectionDeclarations, bytes := decls },
    { kind := packageSectionInitGlobals, bytes := initGlobals },
    { kind := packageSectionHostImports, bytes := hostImports },
    { kind := packageSectionExportSummaries, bytes := exportSummaries },
    { kind := packageSectionInterfaceManifest, bytes := interfaceManifest },
    { kind := packageSectionStrings, bytes := strings },
    { kind := packageSectionNames, bytes := names }
  ]

def emitPackageM (closure : Closure) (manifest : InterfaceManifest) : EmitM Unit := do
  let sections ← packageSections closure manifest
  emitRawString emitFixedU32 packageMagic
  emitFixedU32 currentPackageFormatVersion
  emitFixedU32 (closure.decls.size + closure.externs.size)
  emitPackageSectionDirectory sections
  sections.forM fun pkgSection => emitBytes pkgSection.bytes

def emitPackage (closure : Closure) (manifest : InterfaceManifest) : Except String ByteArray := do
  let (_, state) ← (emitPackageM closure manifest).run {}
  return state.bytes

end Vir.GeneratePackage
