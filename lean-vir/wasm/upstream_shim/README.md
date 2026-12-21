# Upstream Shim

Local `wasm32-wasip1` boundary for running Lean 4's real IR interpreter
(`third_party/lean4-src/src/library/ir_interpreter.cpp`, kept unmodified).
Authoritative ABI, format/manifest versions, runtime limitations, and pinned
upstream links live in
[UPSTREAM_BOUNDARY.md](../../docs/reference/UPSTREAM_BOUNDARY.md),
[OBJECT_ABI.md](../../docs/reference/OBJECT_ABI.md), and
[web/src/runtime/versions.js](../../web/src/runtime/versions.js).

## Directory map

- `package/`: `.irpkg` section/IR decoding, loaded package state, declaration
  lookup behind `package/decl_provider.h`, call-slot summaries, host-import
  trampolines, and package-backed init globals (plus native-only builder and
  decoder tests excluded from the Wasm link).
- `abi/`: exported JS/Wasm ABI entry points for package calls, closures, owned
  Lean objects, `Lean.Level`/`Lean.Expr`, and Wasm-owned `externref` resource
  roots (`resource_roots.{cpp,h}`).
- `interpreter/`: upstream interpreter lifecycle, `lean_ir_find_env_decl` hooks,
  argument lookup (`lookup_args.h`), and package-scoped interpreter session.
- `runtime/`: shim-owned native extern wrappers (`native_symbols.cpp`),
  restricted symbol lookup, `Name`/structural identity helpers, single-threaded
  `*_once_cold` initialization (`once.cpp`), heap growth, IO error/trap
  diagnostics, and constrained WASI/environment providers.
- `bench/`: local WASI engine benchmark entry point (excluded from browser Wasm).

## Editing rules

- Keep `third_party/lean4-src/src/library/ir_interpreter.cpp` unmodified.
- Keep static declaration lookup behind `package/decl_provider.h`.
- Keep native symbol lookup restricted to `Vir/Compiler/NativeExterns.lean` and
  generated registries; never add general dynamic lookup without a concrete
  runtime case.
- Prefer fail-fast stubs over fabricated kernel metadata.
- Set `generateBoxedWrapper := true` whenever Lean's generated boxed adapter
  suffices; keep handwritten `___boxed` implementations in
  `runtime/native_symbols.cpp` only for the explicit allowlist enforced by
  `scripts/native/inventory-native-wrappers.mjs`.
- Stage0 Lean support modules listed in `native-support-sources.txt` are
  prelinked behind local exceptions and generated adapters before the strict
  final link (`scripts/build-upstream-probe.sh`).

## Validation

```bash
npm run check:native-externs
npm run check:native-wrappers
npm run generate:boundary-registry && npm run check:boundary-registry
npm run probe:upstream
npm test
```
