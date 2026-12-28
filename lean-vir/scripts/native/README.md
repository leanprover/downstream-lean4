# Native-boundary tooling

Repository-local tooling for the Lean-to-Wasm native boundary behind the npm
commands in [HARNESS.md](../../docs/HARNESS.md#native-and-host-boundaries):

- `check-boundary-registry.mjs`, `native-symbol-registry.mjs`, `native-externs.mjs` — generate and validate the shim registry and extern catalog.
- `inventory-native-wrappers.mjs` — classifies shim boxed adapters and enforces the handwritten allowlist.
- `check-ir-codec-tags.mjs`, `ir-codec-tags.mjs` — validate the IR tag map and generate its C++ header.
- `demo-host-import-targets.mjs` — records the demo host-import surface.
- `object-abi-linker-flags.mjs` — derives linker exports from `web/src/runtime/object-abi-exports.js`.
- `interpreter-abi.mjs` — validates upstream interpreter lookup and Float argument ownership and emits the build ABI header.

Generated headers stay under `build/`. Shim sources live in
`wasm/upstream_shim/`, policy in `Vir/Compiler/NativeExterns.lean`, and wire
tags in `Vir/Package/IRTags.lean`.
