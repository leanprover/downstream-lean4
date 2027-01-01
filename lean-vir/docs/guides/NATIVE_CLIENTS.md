# Native-precompiled clients

This guide covers experimental build-time APIs for Lean tools and document
elaborators using `precompileModules := true` on VIR's pinned Lean toolchain.
For ordinary application setup, see [application setup](APPLICATION_SETUP.md).

Enable native precompilation in your `lakefile.lean` and import VIR's compiler
APIs at meta time:

```lean
package my_document where
  precompileModules := true
```

```lean
module
public import Vir.Resources.Embed
public meta import Vir.Attributes
public meta import Vir.Compiler.Interface.Classify.Signature
public import Vir.Compiler.Interface.Encode
public meta import Vir.Compiler.Interface.Encode
public meta import Vir.Compiler.Interface.ToExpr
```

Your resource library's Lake `needs` prerequisite prepares assets before
embedding (`include_vir_bundle` and `include_vir_runtime_js` from
`Vir.Resources.Embed` only read prepared bytes; `include_vir_assets` lives in
`Vir.Resources.Assets` under `VirResourceRuntime`). Compiler tools can also
meta-import `Vir.GeneratePackage`.

## Independent `expectedExports` generation

`Vir.Interface.analyzeExportInterface` returns
`CoreM (Except ExportInterfaceValidationError ClassifiedSignature)`. On `.ok`,
`signature.toExpectedSignature` produces the typed callable contract (`args`,
`result`, and `effect`) expected by JavaScript's
`createProgram({ expectedExports })`, independently of any produced manifest.
Use `expected.matches actual` to check a classified export or
`a.sameContract b` to compare two expectations. Encode a contract with
`toJson` (compact `String`) or `toJsonValue` / `Lean.toJson` (direct
`Lean.Json` without a parse round-trip) at the JavaScript boundary. The
meta-only `ToExpr` module can embed a typed contract directly in generated Lean
code; `toExpectedSignatureJson` and `toExpectedSignatureJsonValue` remain
available directly on `ClassifiedSignature`:

```lean
elab "expected_signature% " entry:ident : term => do
  let info ← Lean.getConstInfo (← Lean.Elab.realizeGlobalConstNoOverloadWithInfo entry)
  let .ok signature ← Vir.Interface.analyzeExportInterface info.type
    | Lean.throwError "cannot classify expected interface for {entry}"
  return Lean.toExpr signature.toExpectedSignature

def greetContract : Vir.Interface.ExpectedSignature := expected_signature% MyProgram.greet
def greetSignature : String := greetContract.toJson
def expectedExportsPayload : Lean.Json :=
  Lean.Json.mkObj [("MyProgram.greet", Lean.toJson greetContract)]
```

```js
const program = await createProgram({
  runtimeManifestUrl, programPackUrl,
  expectedExports: { "MyProgram.greet": JSON.parse(greetSignature) },
});
```

The runtime compares validated type shapes, argument order, and effect (ignoring
JSON property order and parameter display names; nested descriptors preserve
constructor names and layouts). Import `Vir.Package.Json` directly when writing
a custom encoder.

## Native library boundary

Lake loads whole shared libraries for native-precompiled imports, so never
import the `Vir` umbrella, browser, or React modules (which contain JS-only
externs) in native-precompiled code. Use only the native-safe libraries:

```text
VirPackage        -> VirCompiler, VirPackageFormat
VirCompiler       -> VirPackageFormat
VirResourceCore   -> VirPackageFormat
VirResourceEmbed  -> VirResourceCore
VirRuntime        -> VirCompiler
VirInfoviewServer -> VirPackage, VirInfoviewAssets
```

- `VirCompiler`: markers, classifier, host metadata, interface encoding, import cache.
- `VirPackageFormat`: pure format, JSON, `Name`, and hashing utilities.
- `VirRuntime`: `RuntimeM`, `RuntimeRef` and `Lean.Vir.Error`, for effectful exports.
- `VirPackage`: package generation without resource preparation or Wasm builds.
- `VirResourceCore` / `VirResourceEmbed`: pure resource-bundle values and embedding macros without runtime acquisition.

Three Infoview libraries work without a runtime pack or widget JS bundle.

- `VirInfoviewCore` owns the handle types in `Vir.Infoview.{Client,Panel}.Types`.
  They import `Vir.Js.Types` and stay outside the native server libraries.
- `VirInfoviewAssets` owns `Vir.Infoview.Assets`. An asset-only client can
  serve files and encode bytes without building the package compiler.
- `VirInfoviewServer` owns `Vir.Infoview.Package`. Importing it builds native
  shared libraries for the package generator and its compiler dependencies.

Lake loads the last two libraries natively in downstream imports via
`precompileLibrary`. This adds work to a clean build and speeds up repeated
widget preparation, binary emission and Base64 encoding in the Lean server.
No precompilation setting is required in the importing project.

## Classifier and descriptor API

- `Vir.Compiler.Interface.Classify.Core`: `Vir.Interface.interfaceType` classifies a complete Lean type.
- `Vir.Compiler.Interface.Classify.Signature`: `analyzeExportInterface` (exports) and `classifyHostImportSignature` (host imports).
- `InterfaceType` stores physical storage and field metadata in named records:
  - `.customInductive`: `InductiveConstructor` (`ConstructorStorage`, `InductiveField`)
  - `.structure name label descriptor`: `StructureDescriptor` (`fields`, `trivialField?`, `storage`)
- `InterfaceArg` carries `arg.name` and `arg.type`. `ClassifiedSignature.toExpectedSignature` drops display names and erased implementation slots; `ExpectedSignature.matches` compares the typed call contract through the canonical wire projection. The meta-only `Vir.Compiler.Interface.ToExpr` module embeds `ExpectedSignature` values without serializing them first. `InterfaceType.toJson` / `InterfaceType.toJsonValue` encode a complete `{ native, value }` pair; `ExpectedSignature.toJson` / `ExpectedSignature.toJsonValue` (also `Lean.ToJson`) and `ClassifiedSignature.toExpectedSignatureJson` / `toExpectedSignatureJsonValue` encode ordered pairs + effect without package-local numbering. See [IRPKG_FORMAT.md](../reference/IRPKG_FORMAT.md#interface-descriptors).
- **Recursion keys:** Fully applied Lean expressions compared by `ExprStructEq` (outer metadata stripped; binder names/annotations, nested metadata, and universe levels participate). Exact enclosing matches become lexical references; finite descent through permitted abbreviations and closed-record projections is supported, while growing applications and mutual inductive families are not.
- **Recursive callbacks:** Callbacks cannot reference an enclosing aggregate owner (`InterfaceClassifierError.recursiveCallback owner`); self-contained recursive callback arguments/results remain supported.

## Regression fixture

Run the standalone native-precompiled consumer test (`fixtures/native-client`,
Lean + Node only—no runtime pack acquisition or Wasm build):

```sh
npm run test:native-client
```

It validates native-loaded markers, independent `expectedExports` admission
(rejecting mismatched argument order, effect, or result types), native package
generation, and single-owner Lake library checks.
