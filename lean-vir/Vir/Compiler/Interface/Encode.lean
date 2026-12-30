/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean.Data.Json.FromToJson.Basic
public import Vir.Compiler.Interface.Model
import Vir.Package.Json
import Vir.Package.Name

public section

open Lean

namespace Vir.Interface

open Vir.GeneratePackage

/-- Ordered canonical wire JSON representation shared between compact string
rendering (preserving field order) and direct `Lean.Json` projection. -/
private inductive WireJson where
  | str (value : String)
  | nat (value : Nat)
  | arr (items : Array WireJson)
  | obj (fields : Array (String × WireJson))
  deriving Inhabited

private def wireName (name : Name) : WireJson :=
  .str name.toString

private partial def WireJson.render : WireJson → String
  | .str value => jsonString value
  | .nat value => jsonNat value
  | .arr items => jsonArray (items.map WireJson.render)
  | .obj fields => jsonObject (fields.map fun (name, value) => (name, value.render))

private partial def WireJson.toLeanJson : WireJson → Lean.Json
  | .str value => .str value
  | .nat value => .num (.fromNat value)
  | .arr items => .arr (items.map WireJson.toLeanJson)
  | .obj fields => .mkObj (fields.toList.map fun (name, value) => (name, value.toLeanJson))

private def ConstructorStorage.toWireJson (storage : ConstructorStorage) : WireJson :=
  .obj #[
    ("objectFieldCount", .nat storage.objectFieldCount),
    ("usizeFieldCount", .nat storage.usizeFieldCount),
    ("scalarByteSize", .nat storage.scalarByteSize)
  ]

/-- Convert compiler field layout to the independent native field buffers.
LCNF usize indices include the preceding object-field prefix; the descriptor
indexes the usize buffer itself. -/
private def FieldLayout.toLocationWireJson (storage : ConstructorStorage) : FieldLayout → WireJson
  | .object index =>
      .obj #[
        ("tag", .str "object"),
        ("index", .nat index)
      ]
  | .usize index =>
      .obj #[
        ("tag", .str "usize"),
        ("index", .nat (index - storage.objectFieldCount))
      ]
  | .scalar size offset =>
      .obj #[
        ("tag", .str "scalar"),
        ("size", .nat size),
        ("offset", .nat offset)
      ]

private def nativeTypeWireJson (type : InterfaceType) : WireJson :=
  match type with
  | .nat => .obj #[("tag", .str "nat")]
  | .int => .obj #[("tag", .str "int")]
  | .string => .obj #[("tag", .str "string")]
  | .byteArray => .obj #[("tag", .str "byteArray")]
  | .floatArray => .obj #[("tag", .str "floatArray")]
  | .uint8 => .obj #[("tag", .str "unsigned"), ("width", .nat 8)]
  | .uint16 => .obj #[("tag", .str "unsigned"), ("width", .nat 16)]
  | .uint32 => .obj #[("tag", .str "unsigned"), ("width", .nat 32)]
  | .uint64 => .obj #[("tag", .str "unsigned"), ("width", .nat 64)]
  | .usize => .obj #[("tag", .str "unsigned"), ("width", .str "usize")]
  | .float => .obj #[("tag", .str "float"), ("width", .nat 64)]
  | .float32 => .obj #[("tag", .str "float"), ("width", .nat 32)]
  | .resource .. => .obj #[("tag", .str "resource")]
  | _ => .obj #[("tag", .str "leanObject")]

private def immediateConstructorWireJson (name : Name) : WireJson :=
  .obj #[
    ("name", wireName name),
    ("representation", .str "immediate"),
    ("fields", .arr #[])
  ]

private def FieldCheck.toWireJson : FieldCheck → WireJson
  | .unicodeScalar => .obj #[("tag", .str "unicodeScalar")]
  | .natLt bound => .obj #[("tag", .str "natLt"), ("bound", .str (toString bound))]

mutual

private partial def nativeDescriptorWireJson (type : InterfaceType) : WireJson :=
  let metadata := nativeMetadataFields type
  let fields := #[("type", nativeTypeWireJson type)] ++
    (if metadata.isEmpty then #[] else #[("metadata", .obj metadata)])
  .obj fields

private partial def descriptorRefWireJson (type : InterfaceType) : WireJson :=
  match type with
  | .recursiveRef _ _ depth => .obj #[("ref", .nat depth)]
  | _ => nativeDescriptorWireJson type

private partial def nativeMetadataFields (type : InterfaceType) : Array (String × WireJson) :=
  match type with
  | .array element => #[("arrayElement", descriptorRefWireJson element)]
  | .unit => #[
      ("declaration", wireName `Unit),
      ("constructors", .arr #[immediateConstructorWireJson `Unit.unit])
    ]
  | .bool => #[
      ("declaration", wireName `Bool),
      ("constructors", .arr #[
        immediateConstructorWireJson `Bool.false,
        immediateConstructorWireJson `Bool.true
      ])
    ]
  | .simpleEnum name constructors =>
      let encoded := constructors.map immediateConstructorWireJson
      #[("declaration", wireName name), ("constructors", .arr encoded)]
  | .customInductive name _ constructors =>
      let encoded := constructors.map inductiveConstructorWireJson
      #[("declaration", wireName name), ("constructors", .arr encoded)]
  | .structure name _ descriptor =>
      #[
        ("declaration", wireName name),
        ("constructors", .arr #[structureConstructorWireJson descriptor])
      ]
  | .libraryAdapter name _ descriptor => #[
      ("declaration", wireName name),
      ("adapter", .obj #[
        ("wire", descriptorRefWireJson descriptor.wire),
        ("decode", .str (Vir.nameKey descriptor.decode)),
        ("encode", .str (Vir.nameKey descriptor.encode))
      ])
    ]
  | .resource name _ jsKind => #[
      ("declaration", wireName name), ("jsKind", .str jsKind.wireName)]
  | .function args result effect =>
      let signature := .obj #[
        ("args", .arr (args.map fun arg => descriptorRefWireJson arg.type)),
        ("result", descriptorRefWireJson result),
        ("effect", .str effect.label)
      ]
      #[("signature", signature)]
  | .expr => #[("declaration", wireName `Lean.Expr)]
  | .json => #[
      ("declaration", wireName `Lean.Json),
      ("jsonOperations", .obj (jsonCodecOperations.map fun (role, operation) =>
        (role, .str (Vir.nameKey operation.name))))
    ]
  | _ => #[]

private partial def storedFieldWireJson
    (storage : ConstructorStorage) (name : String) (type : InterfaceType) (layout : FieldLayout) : WireJson :=
  .obj #[
    ("name", .str name),
    ("type", descriptorRefWireJson type),
    ("location", layout.toLocationWireJson storage)
  ]

private partial def nativeFieldWireJson (name : String) (type : InterfaceType) : WireJson :=
  .obj #[
    ("name", .str name),
    ("type", descriptorRefWireJson type)
  ]

private partial def inductiveConstructorWireJson (constructor : InductiveConstructor) : WireJson :=
  if constructor.fields.isEmpty then
    immediateConstructorWireJson constructor.constructorName
  else
    let fields := constructor.fields.map fun field =>
      storedFieldWireJson constructor.storage field.name field.type field.layout
    .obj (#[
      ("name", wireName constructor.constructorName),
      ("representation", .str "object"),
      ("storage", constructor.storage.toWireJson),
      ("fields", .arr fields)
    ] ++ (constructor.operation?.toArray.map fun name => ("operation", .str (Vir.nameKey name))))

private partial def structureConstructorWireJson (descriptor : StructureDescriptor) : WireJson :=
  match descriptor.trivialField?, descriptor.fields.toList with
  | some _, [field] =>
      .obj #[
        ("name", wireName descriptor.constructorName),
        ("representation", .str "identity"),
        ("fields", .arr #[nativeFieldWireJson field.name field.type])
      ]
  | _, _ =>
      let fields := descriptor.fields.map fun field =>
        storedFieldWireJson descriptor.storage field.name field.type field.layout
      .obj (#[
        ("name", wireName descriptor.constructorName),
        ("representation", .str "object"),
        ("storage", descriptor.storage.toWireJson),
        ("fields", .arr fields)
      ] ++ (descriptor.operation?.toArray.map fun name => ("operation", .str (Vir.nameKey name))))

private partial def recordFieldWireJson
    (key : String) (path : Array Nat) (type : InterfaceType) (check? : Option FieldCheck := none) : WireJson :=
  .obj (#[
    ("key", .str key),
    ("path", .arr (path.map WireJson.nat)),
    ("value", valueInterfaceWireJson type)
  ] ++ (match check? with | none => #[] | some check => #[("check", check.toWireJson)]))

private partial def variantCaseWireJson
    (kind : String) (fields : Array (String × InterfaceType)) : WireJson :=
  match constructorPayload fields with
  | .none => .obj #[
      ("kind", .str kind),
      ("payload", .str "none")
    ]
  | .value (_, valueType) => .obj #[
      ("kind", .str kind),
      ("payload", .str "value"),
      ("value", valueInterfaceWireJson valueType)
    ]
  | .fields fields =>
      let encodedFields := fields.mapIdx fun index field =>
        recordFieldWireJson field.1 #[index] field.2
      .obj #[
        ("kind", .str kind),
        ("payload", .str "fields"),
        ("fields", .arr encodedFields)
      ]

private partial def inductiveVariantValueWireJson
    (name : Name) (constructors : Array InductiveConstructor) : WireJson :=
  let cases := constructors.map fun constructor =>
    let fields := constructor.fields.map fun field => (field.name, field.type)
    variantCaseWireJson (constructorLabel name constructor.constructorName) fields
  .obj #[
    ("tag", .str "variant"),
    ("cases", .arr cases)
  ]

private partial def inheritedRecordFieldsWireJson
    (fields : Array StructureField) (pathPrefix : Array Nat := #[]) : Array WireJson := Id.run do
  let mut result : Array WireJson := #[]
  for h : index in *...fields.size do
    let field := fields[index]
    let path := pathPrefix.push index
    if field.isSubobject then
      match field.type with
      | .structure _ _ parent =>
          result := result ++ inheritedRecordFieldsWireJson parent.fields path
      | _ =>
          result := result.push (recordFieldWireJson field.name path field.type field.check?)
    else
      result := result.push (recordFieldWireJson field.name path field.type field.check?)
  return result

private partial def customInductiveValueWireJson
    (name : Name) (constructors : Array InductiveConstructor) : WireJson :=
  match linkedListElement? name constructors with
  | some element => .obj #[
      ("tag", .str "sequence"),
      ("element", valueInterfaceWireJson element),
      ("chain", .obj #[
        ("nil", .nat 0), ("cons", .nat 1),
        ("head", .nat 0), ("tail", .nat 1)
      ])
    ]
  | none => inductiveVariantValueWireJson name constructors

private partial def valueInterfaceWireJson (type : InterfaceType) : WireJson :=
  match type with
  | .unit => .obj #[("tag", .str "unit")]
  | .nat | .int | .uint64 => .obj #[("tag", .str "bigint")]
  | .uint8 | .uint16 | .uint32 | .usize | .float | .float32 =>
      .obj #[("tag", .str "number")]
  | .string => .obj #[("tag", .str "string")]
  | .byteArray => .obj #[("tag", .str "bytes")]
  | .floatArray => .obj #[("tag", .str "float64Array")]
  | .bool => .obj #[
      ("tag", .str "boolean"),
      ("false", .nat 0),
      ("true", .nat 1)
    ]
  | .array element => .obj #[
      ("tag", .str "sequence"),
      ("element", valueInterfaceWireJson element)
    ]
  | .simpleEnum name constructors =>
      let cases := constructors.map fun constructor => .str (constructorLabel name constructor)
      .obj #[("tag", .str "enum"), ("cases", .arr cases)]
  | .recursiveRef .. => .obj #[("tag", .str "recursive")]
  | .customInductive name _ constructors => customInductiveValueWireJson name constructors
  | .structure _ _ descriptor => .obj #[
      ("tag", .str "record"),
      ("fields", .arr (inheritedRecordFieldsWireJson descriptor.fields))
    ]
  | .libraryAdapter _ _ descriptor => .obj #[
      ("tag", .str "adapted"),
      ("wire", valueInterfaceWireJson descriptor.wire)
    ]
  | .resource .. => .obj #[("tag", .str "jsReference")]
  | .function args result _ =>
      .obj #[
        ("tag", .str "function"),
        ("args", .arr (args.map fun arg => valueInterfaceWireJson arg.type)),
        ("result", valueInterfaceWireJson result)
      ]
  | .expr => .obj #[("tag", .str "expr")]
  | .json => .obj #[("tag", .str "json")]
  | .leanObject => .obj #[("tag", .str "leanReference")]

private partial def InterfaceType.toWireJson (ty : InterfaceType) : WireJson :=
  .obj #[
    ("native", descriptorRefWireJson ty),
    ("value", valueInterfaceWireJson ty)
  ]

end

private def InterfaceEffect.toWireJson (effect : InterfaceEffect) : WireJson :=
  .str effect.label

private def ExpectedSignature.toWireJson (signature : ExpectedSignature) : WireJson :=
  .obj #[
    ("args", .arr (signature.args.map InterfaceType.toWireJson)),
    ("result", signature.result.toWireJson),
    ("effect", signature.effect.toWireJson)
  ]

/-- Canonical wire projection of `InterfaceType` as a `Lean.Json` value. -/
def InterfaceType.toJsonValue (ty : InterfaceType) : Lean.Json :=
  ty.toWireJson.toLeanJson

/-- Compact JSON encoding of `InterfaceType` preserving canonical field order. -/
def InterfaceType.toJson (ty : InterfaceType) : String :=
  ty.toWireJson.render

/-- Canonical wire projection of `InterfaceEffect` as a `Lean.Json` value. -/
def InterfaceEffect.toJsonValue (effect : InterfaceEffect) : Lean.Json :=
  effect.toWireJson.toLeanJson

/-- Compact JSON encoding of `InterfaceEffect`. -/
def InterfaceEffect.toJson (effect : InterfaceEffect) : String :=
  effect.toWireJson.render

/-- Canonical wire projection of an independent callable expectation as a
`Lean.Json` value, matching `ExpectedSignature.toJson` without a parse
round-trip. -/
def ExpectedSignature.toJsonValue (signature : ExpectedSignature) : Lean.Json :=
  signature.toWireJson.toLeanJson

/-- Encode an independent callable expectation for `expectedExports`. -/
def ExpectedSignature.toJson (signature : ExpectedSignature) : String :=
  signature.toWireJson.render

instance : ToJson InterfaceType := ⟨InterfaceType.toJsonValue⟩
instance : ToJson InterfaceEffect := ⟨InterfaceEffect.toJsonValue⟩
instance : ToJson ExpectedSignature := ⟨ExpectedSignature.toJsonValue⟩

/-- Compare the exact independent JavaScript value contracts. Comparison uses
the same canonical wire projection as `ExpectedSignature.toJson`, so Lean
display labels and nested callback argument names omitted by the wire schema
cannot create false mismatches. -/
def ExpectedSignature.sameContract (a b : ExpectedSignature) : Bool :=
  a.effect == b.effect && a.args.size == b.args.size &&
    ((a.args == b.args && a.result == b.result) || a.toJson == b.toJson)

/-- Check that an analyzed export has the expected JavaScript value contract. -/
def ExpectedSignature.matches (expected : ExpectedSignature) (actual : ClassifiedSignature) : Bool :=
  expected.sameContract actual.toExpectedSignature

/-- Independent callable expectation as a `Lean.Json` value for structured
consumers embedding `expectedExports` without a `Lean.Json.parse` round-trip. -/
def ClassifiedSignature.toExpectedSignatureJsonValue (signature : ClassifiedSignature) : Lean.Json :=
  signature.toExpectedSignature.toJsonValue

/-- Independent callable expectation for `expectedExports`. Argument display
names and erased implementation slots do not cross the JavaScript boundary. -/
def ClassifiedSignature.toExpectedSignatureJson (signature : ClassifiedSignature) : String :=
  signature.toExpectedSignature.toJson

end Vir.Interface
