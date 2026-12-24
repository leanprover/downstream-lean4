# Shared Upstream-Direct Benchmark Slices (`bench-slice/v1`)

Each directory under `slices/<id>/` defines a self-contained validation and
benchmark slice against **unmodified upstream Lean repositories** (or the Lean
stdlib) pinned by exact 40-character Git commit SHA.

This layout is designed to be shared directly between **VIR** and **FIR** (and
movable with `benchmarks/browser/` into a standalone shared repository with zero
producer protocol changes):

- **Upstream repositories are strictly read-only.** Neither VIR nor FIR writes
  `.lake/` build state, edits `lakefile.lean`, or maintains fork-only benchmark
  glue inside upstream checkouts.
- **Transitive Lean dependencies are pinned explicitly** in `slice.json`
  `sources` and wired offline through out-of-tree `srcDir` source views.
- **Backend producers remain independent.** VIR and FIR may compile the exact
  same upstream commit SHA under their own Lean toolchains (e.g. VIR `v4.37.1`
  vs FIR `v4.37.x`), recording both `upstreamLeanToolchain` and
  `effectiveLeanToolchain` in build receipts.
- **Node parity runs first (zero browser/Playwright dependency).** Every slice
  produces or checks a deterministic `parity-vectors.json` verified against a
  standalone native-Lean reference oracle (plus independent checks such as
  `zlib.inflateRawSync` for `lean-zip`). Browser catalog integration consumes
  the same contracts afterward.
- **Frozen catalog sets remain immutable.** Slice variants set
  `"notFrozenCatalogSet": true` and use distinct candidate/set IDs so historical
  controls (`lean-zip-browser-set-0001`, `prettyM-bounded-set-0003`,
  `illuminate-player-set-0002`) are never relabeled or overwritten.

## Slice layout

```text
slices/<id>/
  slice.json                  # bench-slice/v1 descriptor (pins, entry, contracts, FFI policy)
  vectors.mjs                 # optional pure-Node deterministic vector generator / verifier
  externs/                    # optional slice-owned VIR client-native extern manifest
  lean/                       # thin out-of-tree Lean entry wrappers & NativeOracle.lean
  run-vir-parity.mjs          # VIR Node-first build + native oracle + parity runner
```

## Active slices

| Slice | Variant | Upstream source pins (`v4.37.0`) | Entry / Contract | VIR routes |
| --- | --- | --- | --- | --- |
| `lean-zip` | `module-437-v1` | `ejgallego/lean-zip@be618060d302` (`kim-em/lean-zip@7fed821e5bef` module port), `ejgallego/lean-zip-common@677ee32521a6` (`kim-em/lean-zip-common@d52d880df593` module port) | `Zip.Native.Deflate.deflateRaw` (`ByteArray -> UInt8 -> ByteArray`); exact native-oracle bytes + `zlib.inflateRawSync` | `vir-fallback` (pure-Lean `vir_extern_fallback`, zero C FFI in Wasm) and `vir-client-native` (compiles upstream `c/bytearray_wide_ffi.c` via `externs/vir-native-externs.json`) |
| `prettyM` | `stdlib-437-v1` | Lean stdlib (`sources: {}`) | `Std.Format.prettyM` (`Std.Format -> Nat -> Nat -> Nat -> PrettyTrace`); exact text SHA-256 + ordered style events | `vir` (stdlib `.irpkg`, zero C FFI, zero JS host imports) |
| `illuminate` | `upstream-437-v1` | `leanprover/illuminate@81c656a1af8a` (unmodified upstream, already uses `module`) | `Illuminate.Diagram.renderDiagram` (`Nat -> Nat -> String`); exact native-oracle SVG + SHA-256 | `vir` (`.irpkg`, zero C FFI, zero JS host imports) |

## Running Node parity locally

Prepare clean depth-1 upstream checkouts (e.g. under ignored `_sources/`) at the
exact commit SHAs declared in each `slice.json`, build VIR (`Vir`, `vir_irpkg`,
and `web/public/vir-upstream.wasm`), then run from the repository root:

```sh
# 1. lean-zip (vir-fallback, 7-case suite)
node benchmarks/browser/slices/lean-zip/run-vir-parity.mjs \
  --lean-zip benchmarks/browser/_sources/lean-zip-module-437 \
  --zip-common benchmarks/browser/_sources/lean-zip-common-module-437 \
  --vir-root . \
  --out benchmarks/browser/_artifacts/slices/lean-zip-module-437-suite \
  --route vir-fallback --study suite

# 1b. lean-zip (vir-client-native, compiling upstream c/bytearray_wide_ffi.c into Wasm)
# Requires WASI_SDK_PATH and LEAN4_SRC when --wasm is omitted.
# The built runtime is copied to --out/vir-client-native.wasm and any existing
# web/public/vir-upstream*.wasm is restored afterward. --route vir-fallback also
# probes and rejects any Wasm runtime that implements lean-zip client-native
# externs natively.
node benchmarks/browser/slices/lean-zip/run-vir-parity.mjs \
  --lean-zip benchmarks/browser/_sources/lean-zip-module-437 \
  --zip-common benchmarks/browser/_sources/lean-zip-common-module-437 \
  --vir-root . \
  --out benchmarks/browser/_artifacts/slices/lean-zip-module-437-client-native \
  --route vir-client-native --study suite

# 2. prettyM (5 canonical vectors, or pass --vectors PATH for FIR parity-vectors.json)
node benchmarks/browser/slices/prettyM/run-vir-parity.mjs \
  --vir-root . \
  --out benchmarks/browser/_artifacts/slices/prettyM-stdlib-437

# 3. illuminate (5-case SVG suite against unmodified leanprover/illuminate)
node benchmarks/browser/slices/illuminate/run-vir-parity.mjs \
  --illuminate benchmarks/browser/_sources/illuminate-upstream \
  --vir-root . \
  --out benchmarks/browser/_artifacts/slices/illuminate-upstream-437-suite \
  --study suite
```

All runners verify that managed output/project paths are disjoint from all
read-only upstream checkouts before writing, verify upstream checkouts remain
clean at their exact pinned revisions after building, emit `parity-vectors.json`
from their standalone native-Lean oracle plus `result.json` (with `provenance`
recording repo commit/dirty state and slice content digest) into `--out`, and
label developer-machine timings explicitly as post-parity diagnostic
observations only.
