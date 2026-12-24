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
public meta import Vir.Compiler.Interface.Encode
```

Your resource library's Lake `needs` prerequisite prepares assets before
embedding (`include_vir_bundle` and `include_vir_runtime_js` from
`Vir.Resources.Embed` only read prepared bytes; `include_vir_assets` lives in
`Vir.Resources.Assets` under `VirResourceRuntime`). Compiler tools can also
meta-import `Vir.GeneratePackage`.

## Independent `expectedExports` generation

`Vir.Interface.analyzeExportInterface` returns
`CoreM (Except ExportInterfaceValidationError ClassifiedSignature)`. On `.ok`,
`signature.toExpectedSignatureJson` encodes the type-only `args`, `result`, and
`effect` expected by JavaScript's `createProgram({ expectedExports })`
independently of any produced manifest:

```lean
elab "expected_signature% " entry:ident : term => do
  let info ← Lean.getConstInfo entry.getId
  let .ok signature ← Vir.Interface.analyzeExportInterface info.type
    | Lean.throwError "cannot classify expected interface for {entry}"
  return Lean.mkStrLit signature.toExpectedSignatureJson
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
VirPackage       -> VirCompiler, VirPackageFormat
VirCompiler      -> VirPackageFormat
VirResourceCore  -> VirPackageFormat
VirResourceEmbed -> VirResourceCore
VirRuntime       -> VirCompiler
```

- `VirCompiler`: markers, classifier, host metadata, interface encoding, import cache.
- `VirPackageFormat`: pure format, JSON, `Name`, and hashing utilities.
- `VirRuntime`: `RuntimeM`, `RuntimeRef` and `Lean.Vir.Error`, for effectful exports.
- `VirPackage`: package generation without resource preparation or Wasm builds.
- `VirResourceCore` / `VirResourceEmbed`: pure resource-bundle values and embedding macros without runtime acquisition.

`VirInfoviewCore` (`Vir.Infoview.{Client,Panel}.Types`, `Assets`, `Package`)
avoids `virRuntimePack` acquisition and widget JS bundling, but its handle-type
modules still import `Vir.Js.Types` (owned by `Vir`) and `Package` imports
`VirPackage`—so it is **bundle-free**, not `Vir`-free.

## Classifier and descriptor API

- `Vir.Compiler.Interface.Classify.Core`: `Vir.Interface.interfaceType` classifies a complete Lean type.
- `Vir.Compiler.Interface.Classify.Signature`: `analyzeExportInterface` (exports) and `classifyHostImportSignature` (host imports).
- `InterfaceType` stores physical storage and field metadata in named records:
  - `.customInductive`: `InductiveConstructor` (`ConstructorStorage`, `InductiveField`)
  - `.structure name label descriptor`: `StructureDescriptor` (`fields`, `trivialField?`, `storage`)
- `InterfaceArg` carries `arg.name` and `arg.type`. `InterfaceType.toJson` encodes a complete `{ native, value }` pair; `ClassifiedSignature.toExpectedSignatureJson` encodes ordered pairs + effect without package-local numbering. See [IRPKG_FORMAT.md](../reference/IRPKG_FORMAT.md#interface-descriptors).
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
