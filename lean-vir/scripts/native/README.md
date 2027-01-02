# Native-boundary tooling

Repository-local tooling for the Lean-to-Wasm native boundary behind the npm
commands in [HARNESS.md](../../docs/HARNESS.md#native-and-host-boundaries):

- [Lean’s wrapper generator](../../tools/GenerateNativeWrappers.lean) emits one lookup table for generated and handwritten adapters and native constants.
  For the built-in registry, `native-externs.mjs` matches each row to the
  internal catalog by structural declaration key. Lean supplies the C provider
  (`symbol`), the interpreter stem (`lookupStem`) and the exact C identifier
  (`lookupTarget`). Several adapters can call one provider. Client manifests
  are exercised separately by `npm run check:client-native-externs`.
- `inventory-native-wrappers.mjs` — classifies shim boxed adapters and enforces the handwritten allowlist.
- `check-ir-codec-tags.mjs`, `ir-codec-tags.mjs` — validate the IR tag map and generate its C++ header.
- `demo-host-import-targets.mjs` — records the demo host-import surface.
- `object-abi-linker-flags.mjs` — derives linker exports from `web/src/runtime/object-abi-exports.js`.
- `interpreter-abi.mjs` — checks interpreter hooks and literal layouts in
  `library/ir_interpreter.cpp`, exit hooks in `runtime/io.h` and reference
  operations in `include/lean/lean.h` from the selected Lean source tree.
  The nightly runtime artifact includes the generated
  `upstream-probe/include/vir_interpreter_abi.h` and
  `fixtures/boundary-st-ref-field.report.md`. The header records the available
  ABI. Look for `ST.Prim.Ref.getField` in the report to confirm Lean fused
  the projection. The fixture also reads a seed with `ST.Prim.Ref.get`.

Generated headers stay under `build/`. Shim sources live in
`wasm/upstream_shim/`, policy in `Vir/Compiler/NativeExterns.lean`, and wire
tags in `Vir/Package/IRTags.lean`.
