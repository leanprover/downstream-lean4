# Client-Native Externs

Compile project-owned C/C++ providers into a browser Wasm runtime without
adding them to VIR's built-in catalog. Keep a transparent Lean reference body
and `vir_extern_fallback` so generic builds stay portable:

```lean
module
public import Vir

@[extern "my_project_increment"]
public def MyProject.increment (value : UInt32) : UInt32 := value + 1

vir_extern_fallback MyProject.increment
```

Without a manifest, packaging uses the Lean body. With a manifest, the
declaration packages as a native extern and the runtime links a generated boxed
adapter plus the client C/C++ provider (loading that `.irpkg` into a generic
runtime fails during preparation, naming the extern). C++ providers must export
unmangled `extern "C"` symbols.

- **Runtime errors:** Return a pure value, or an explicit `Except String α`
  for fallible calls, to use a provider from `RuntimeM`; `RuntimeM` is not
  `IO`, so only a module initializer can call an `IO` provider. Direct
  `RuntimeM`/`DomM`/`ReactM` results are rejected on native externs (keep
  runtime actions in Lean and use `@[vir_js]` for JS calls).

## Manifest (`lean-vir-native-externs.json`)

Place at the client Lake project root (all three arrays nonempty, duplicate-free,
normalized relative provider paths; `.c` compiles as C11, `.cc`/`.cpp`/`.cxx`
as C++20):

```json
{
  "format": "lean-vir-client-native-externs",
  "version": 1,
  "modules": ["MyProject.Native"],
  "externs": ["MyProject.increment"],
  "providerSources": ["c/native.c"]
}
```

## Build, package, and inspect

Build client modules first, then pass the **same** manifest to both the Wasm
build and package generation (mutually exclusive with
`VIR_NATIVE_EXTERN_EXTRAS_FILE`; rejected by resource-pack `virResourcePack`
builds):

```bash
lake -d /path/to/client build

VIR_NATIVE_EXTERN_MANIFEST=/path/to/client/lean-vir-native-externs.json \
  npm run build:demo

VIR_NATIVE_EXTERN_MANIFEST=/path/to/client/lean-vir-native-externs.json \
  lake -d /path/to/client env \
  /path/to/lean-vir/.lake/build/bin/vir_irpkg \
  output.irpkg output.report.md --target-marked-module ClientExports
```

Deploy the resulting manifest-specific Wasm together with its matching `.irpkg`
files; rebuild without `VIR_NATIVE_EXTERN_MANIFEST` to restore the generic
runtime. Inspect static closure impact with `VIR_NATIVE_EXTERN_MANIFEST=... npm run analyze:target-surface -- ...`.

## Validation

Tooling rejects malformed manifests, unknown declarations, collisions or
boxed-ABI stem conflicts with built-ins, missing provider files/symbols, Wasm
signature mismatches, and duplicate/unresolved symbols at strict link (native
lookup stays closed to selected symbols only).

When two declarations share a [lookup stem](UPSTREAM_BOUNDARY.md#native-boxed-wrappers),
the generator reports the first mismatch in declaration order. Parameter
numbers start at one and include erased proof arguments.

```bash
npm run check:client-native-externs
node tests/native/client-native-provider-cache.mjs   # builds & executes; run npm run build:demo after to restore generic Wasm
```

Checked-in example: `fixtures/client-native-extern/`.
