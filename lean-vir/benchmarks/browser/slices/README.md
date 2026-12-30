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
| `prettyM` | `stdlib-437-v1` | Lean stdlib (`sources: {}`) | `Std.Format.prettyM` (`Std.Format -> Nat -> Nat -> Nat -> PrettyTrace`); exact text SHA-256 + ordered style events | `vir` (stdlib `.irpkg`, zero C FFI, zero JS host imports); `hillclimb.mjs --slice prettyM` also supports `native`, `fir-native`, and `emscripten` |
| `illuminate` | `upstream-437-v1` | `leanprover/illuminate@81c656a1af8a` (unmodified upstream, already uses `module`) | `Illuminate.Diagram.renderDiagram` (`Nat -> Nat -> String`); exact native-oracle SVG + SHA-256 | `vir` (`.irpkg`, zero C FFI, zero JS host imports) |
| `con-leche` | `upstream-437-v1` | `leanprover/con-leche@441d63e48b1f` (unmodified upstream, already uses `module`, zero external deps) | `ConLeche.Cached.checkDecls` (`ByteArray -> UInt32`, verdict `0=ok\|1=invalid\|2=notImplemented\|3=internal`); exact native-oracle verdict + 30 pinned `tests/e2e/*.ndjson` SHA-256s | `vir-client-native` (slice-local shim for `ConLeche.natHash` -> `lean_nat_hash` from `<lean/lean.h>` via `externs/vir-native-externs.json`, zero custom upstream C files) |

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

# 4. con-leche (19-case canonical parity suite or 11-point scale ladder against unmodified leanprover/con-leche)
node benchmarks/browser/slices/con-leche/run-vir-parity.mjs \
  --con-leche benchmarks/browser/_sources/con-leche-upstream \
  --vir-root . \
  --out benchmarks/browser/_artifacts/slices/con-leche-upstream-437-suite \
  --study suite
```

All runners verify that managed output/project paths are disjoint from all
read-only upstream checkouts before writing, verify upstream checkouts remain
clean at their exact pinned revisions after building, emit `parity-vectors.json`
from their standalone native-Lean oracle plus `result.json` (with `provenance`
recording repo commit/dirty state and slice content digest) into `--out`, and
label developer-machine timings explicitly as post-parity diagnostic
observations only.

## Compiler hill-climbing CLI (`hillclimb.mjs`)

For iterative runtime optimization across **`lean-zip`** (default),
**`prettyM`**, **`illuminate`**, and **`con-leche`**, use `slices/hillclimb.mjs` (or
`npm --prefix benchmarks/browser run hillclimb --`):

| Slice (`--slice`) | Supported backends | Default case / study | Parametric knobs & units | Output & verification |
| --- | --- | --- | --- | --- |
| `lean-zip` (default) | `native`, `vir-fallback`, `vir-client-native`, `fir-native`, `emscripten` | `structured-16k@L6` / `--study suite` | `--kind repeated\|random\|structured`, `--sizes` (bytes), `--levels 1..10`, `--timing-phase total\|execute`; `MiB/s` & `time ~ bytes^alpha` | Raw DEFLATE bytes; cross-backend byte-exact parity + independent `zlib.inflateRawSync` (`inflate-only` for single-implementation sweeps) |
| `prettyM` | `native`, `vir`, `fir-native`, `emscripten` | `nested-256@W80` / `--study quick` (`suite` adds 4 parametric cases) | `--kind nested\|fill\|deep` (`deep` capped at depth `256`, default sizes `16,32,64,128`), `--sizes` (leaves/depth), `--widths`, `--timing-phase total\|execute`; `Nodes/s` & `time ~ nodes^alpha` over actual AST node count (`input_nodes`), with `workload_scale` and UTF-8 JSON `input_bytes` reported separately | Canonical UTF-8 JSON `PrettyTrace` (`{"text":...,"events":[...]}`); strict pre-coercion event carrier checks + exact cross-backend parity (canonical corpus vectors check golden `expectedTrace`; single-implementation parametric runs without an oracle are marked `STRUCTURE-ONLY (UNVALIDATED)` and excluded from review analysis) |
| `illuminate` | `native`, `vir`, `fir-native` (`integration/examples/` + `fir-wasm-runtime.mjs`), `emscripten` | `grid-48` / `--study suite` | `--kind grid\|ring` for `sweep` (`badge-<N>` supported for `parity`/`run`/`compare`/`profile`), `--sizes` (element count, capped at `2048`), `--timing-phase total\|execute`; `Elem/s` & `time ~ elements^alpha` | Deterministic UTF-8 SVG document (`<svg ...>...</svg>`); structural SVG/UTF-8 check + exact cross-backend parity (single-implementation runs without `--expected-sha256` are marked `STRUCTURE-ONLY (UNVALIDATED)` and excluded from review analysis) |
| `con-leche` | `native`, `vir-client-native`, `fir-native` (`integration/examples/` + `fir-wasm-runtime.mjs`), `emscripten` | `prop_proj` / `--study suite` (19 fixtures) | `--kind scale\|quick\|suite` (`scale` runs the 11-point `3.5 KB` -> `884 KB` mixed-corpus ladder; optional `--sizes` filters by exact byte size), `--con-leche-dir PATH` (auto-discovered from `--fir-root` or `--artifacts-dir`), `--timing-phase total\|execute`; per-case `MiB/s` & ratios (scaling exponents omitted for this mixed corpus) | Canonical UTF-8 verdict JSON (`{"verdict":0..3,"label":...}\n`); exact input SHA-256 verification + golden-corpus verdict oracle + cross-backend verdict agreement (all backends warm `builtinPreludeE` once before steady timing) |

Subcommands:

- **`check-env`**: inspect artifact readiness and resolved paths across a slice's
  backends using `--artifacts-dir DIR`, `--fir-root DIR`, and `--vir-root DIR`
  (explicit artifact flags always take precedence and fail closed if missing).
  Pass `--backends LIST` to exit non-zero if any requested backend is missing.
  Also checks `LEAN_PROFILE_SKILL_DIR` (`--profile-skill-dir`) for
  `build_review.py` and `summarize_profile.py`.
- **`run`**: single-backend driver (`--slice S --backend SPEC --case SPEC [--out-bytes FILE | --stdout-bytes]`).
  `--out-bytes` uses exclusive creation (refuses to overwrite existing files).
  Pass `--stdout-bytes` to write deterministic output bytes directly to `stdout`
  (raw DEFLATE bytes for `lean-zip`; canonical UTF-8 JSON `PrettyTrace` for
  `prettyM`) so `lean-profile-skill`'s `compare_commands.py` +
  `check_outputs.py --expected <ref>` + `import_comparison.py` can compare and
  validate every run directly. Note that `compare_commands.py` over
  `hillclimb run` measures whole-process wall time (startup + instantiation +
  repeats), whereas `hillclimb compare` measures in-process steady-state AB/BA
  durations.
- **`parity`**: gates exact byte-for-byte agreement across `>= 2` **distinct
  implementations** (enforced by artifact `executionFingerprint`, not just
  labels), checking `zlib.inflateRawSync` on `lean-zip` and strict event
  carriers + canonical corpus traces on `prettyM`.
- **`sweep`**: parametric scalability sweep reporting medians, IQR, throughput
  (`MiB/s` or `Nodes/s`), ratio vs `native`, and empirical log-log scaling
  exponent `alpha` (plus `tailExponent`, flagging `SUPERLINEAR (>1.30)`). Emits
  `sweep.json`, `sweep.md`, `identity-check.json`, per-case
  `observations-*.jsonl`, and an unpaired `lean-profile-review-alpha`
  `review-input.json` directly consumable by
  `lean-profile-skill/scripts/build_review.py` (or pass `--render-review` with
  `--profile-skill-dir PATH` / `LEAN_PROFILE_SKILL_DIR` to render
  `<out>/review/index.html` in one step; add `--plots` for Matplotlib figures).
  Any post-run identity drift invalidates the entire bundle (`included: false`,
  exponents withheld).
- **`compare`**: order-balanced AB/BA comparison (`--passes` even `>= 2`,
  `>= 6` required for a directional verdict), refusing to overwrite `--out`,
  verifying exact output parity on every repeat/pass, and emitting
  `compare.json`, `identity-check.json`, `observations.jsonl`, and
  `review-input.json` (`lean-profile-review-alpha`, positive `paired_savings_ns`
  = faster candidate) directly consumable by `build_review.py` (or rendered
  directly to `<out>/review/index.html` with `--render-review`). Same-build
  comparisons (equal `executionFingerprint`) on generated `prettyM` cases
  without a golden trace or `--expected-sha256` retain raw measurements for
  noise analysis only, mark observations `validated: false` /
  `exclude_reason: "no_semantic_oracle"`, and withhold any directional verdict.
  Pass `--ledger PATH --id ID --hypothesis TEXT` to append an
  `experiment-record` JSONL entry.
- **`profile`**: strictly isolated diagnostic attribution (never mixed into
  headline timings):
  - Wasm backends (`vir`, `vir-fallback`, `vir-client-native`, `fir-native`,
    `emscripten`): V8 `node:inspector` CPU profile weighted by `timeDeltas`
    (excluding `node:inspector` handshake overhead and post-call trace
    normalization/hashing), automatically resolving unstripped VIR `.dev.wasm`
    symbols and FIR `*.wasm.functions.json` sidecars, with quality floor
    (`>= 100` Wasm self samples).
  - `native`: whole-process `perf record` (trying `cycles:u` and `cpu-clock:u`
    with `--user-callchains -g --call-graph dwarf|fp -B` before flat `-B`
    fallback on `perf_event_paranoid >= 2` hosts) or `samply record --save-only`,
    passing raw `perf script -F comm,tid,ip,sym` stacks to `lean-profile-skill`'s
    `summarize_profile.py` when `LEAN_PROFILE_SKILL_DIR` is set and call-graph
    stacks were recorded (and staying self-only otherwise).

**Timing boundaries and `--timing-phase`:** Per-route boundaries are recorded
in `identity.timingBoundary` and `review-input.json`, and slice-specific logic
lives in `slices/<id>/driver.mjs` with shared backend helpers in
`slices/lib/backend-common.mjs`:

- **`--timing-phase total` (default):** `native` measures pure Lean compute
  in-process via `IO.monoNanosNow` (excluding process startup and input
  parsing/I/O), whereas Wasm backends measure JS-to-Wasm input encoding plus
  Wasm execution and output decoding (with harness canonicalization and VIR
  event-list reversal excluded from the timer). Across all four slices
  (`lean-zip`, `prettyM`, `illuminate`, `con-leche`), per-phase medians (`marshalMs`,
  `executeMs`, `decodeMs`, `totalMs`) are also recorded in `run`,
  `sweep.json`/`sweep.md`, and `compare.json`.
- **`--timing-phase execute` (`lean-zip`, `prettyM`, `illuminate`, and `con-leche` `run`, `sweep`, `compare`):**
  isolates compute from JS input encoding and output decoding for compiler
  hill-climbing:
  - `native`: pure `deflateRaw` / `prettyFormatTraceRaw` / `renderSceneSvg` / `checkNdjsonCode` (`IO.monoNanosNow`).
  - `vir` / `vir-fallback` / `vir-client-native`: `VirRuntime.callTimed`
    `executeMs` (`vir_call_resolved_objects` — pure Wasm IR interpreter
    execution, excluding JS lowering and lifting).
  - `fir-native`: on `lean-zip`, adapter `timings.executeMs` (excluding
    `ByteArray` copy and rewind); on `prettyM`, `adapter.execute(prepared)` via
    `process.hrtime.bigint()` (excluding `prepare`/`decode`); on `illuminate`
    and `con-leche`, the Wasm export call inside `callRewound` (excluding input
    encoding, output decoding, and heap rewind; `con-leche` warms
    `builtinPreludeE` once before steady timing).
  - `emscripten`: on `lean-zip`, `fir_lean_zip_c_compress` via
    `process.hrtime.bigint()` (excludes JS `HEAPU8` copy and release; note
    `fir_lean_zip_c_compress` is a bridge-inclusive Wasm call that still
    allocates and `memcpy`s input/output `ByteArray`s in C around `deflateRaw`);
    on `prettyM`/`illuminate`/`con-leche`, adapter `timings.executeMs` via relative `hrtime`
    clock (excludes JS encode/decode; note FIR's current `prettyM` Emscripten
    bridge still performs in-Wasm Lean binary wire decode/encode around
    `prettyM`).

Backend specs accept `<backend>` or `<backend>:/path/to/artifact-or-package`
(or paired VIR overrides `<vir-backend>:/path/a.wasm,/path/a.irpkg`, or
repeatable `--backend SPEC`) so agents can A/B compare two builds of the same
backend directly:

```sh
# --- lean-zip examples ---
# Parametric 4-way scalability sweep
node benchmarks/browser/slices/hillclimb.mjs sweep \
  --slice lean-zip \
  --backends native,fir-native,vir-client-native,vir-fallback \
  --kind structured --sizes 1024,4096,16384,65536 --levels 6 \
  --native-bin PATH --fir-package DIR \
  --vir-wasm PATH --vir-fallback-irpkg PATH \
  --vir-client-native-wasm PATH --vir-client-native-irpkg PATH \
  --out benchmarks/browser/_artifacts/hillclimb/sweep-01

# Order-balanced AB/BA comparison + experiment ledger
node benchmarks/browser/slices/hillclimb.mjs compare \
  --slice lean-zip \
  --baseline vir-fallback --candidate vir-client-native \
  --case structured-16k@L6 --passes 6 --repeats 3 \
  --vir-wasm PATH --vir-fallback-irpkg PATH \
  --vir-client-native-wasm PATH --vir-client-native-irpkg PATH \
  --out benchmarks/browser/_artifacts/hillclimb/compare-01 \
  --ledger benchmarks/browser/_artifacts/hillclimb/ledger.jsonl \
  --id exp-01 --hypothesis "Compile bytearray_wide_ffi.c into VIR Wasm"

# --- prettyM artifact prep & runnable 4-way example ---
# 1. Build prettyM VIR .irpkg + native prettyMSliceBench binary:
node benchmarks/browser/slices/prettyM/run-vir-parity.mjs \
  --vir-root . \
  --out benchmarks/browser/_artifacts/hillclimb/prettyM-vir-native
#    -> produces prettyM-vir.irpkg and project/.lake/build/bin/prettyMSliceBench

# 2. (Optional) Build prettyM Emscripten package via FIR's build-emscripten.sh:
node benchmarks/browser/slices/prettyM/emscripten/build.mjs \
  --fir-root /path/to/fir \
  --deps-root /path/to/lcnf-c-wasm-deps \
  --out benchmarks/browser/_artifacts/hillclimb/prettyM-emscripten \
  --runtime-profile unthreaded

# 3. 4-way parity (suite = 5 canonical vectors + 4 parametric cases) & sweep:
node benchmarks/browser/slices/hillclimb.mjs parity \
  --slice prettyM --backends native,emscripten,fir-native,vir --study suite \
  --native-bin benchmarks/browser/_artifacts/hillclimb/prettyM-vir-native/project/.lake/build/bin/prettyMSliceBench \
  --vir-wasm web/public/vir-upstream.wasm \
  --vir-irpkg benchmarks/browser/_artifacts/hillclimb/prettyM-vir-native/prettyM-vir.irpkg \
  --emscripten-package benchmarks/browser/_artifacts/hillclimb/prettyM-emscripten \
  --fir-package /path/to/fir-prettyM-package \
  --out benchmarks/browser/_artifacts/hillclimb/prettyM-parity

node benchmarks/browser/slices/hillclimb.mjs sweep \
  --slice prettyM --backends native,emscripten,fir-native,vir \
  --kind nested --sizes 32,128,512,2048 --widths 80 \
  --native-bin benchmarks/browser/_artifacts/hillclimb/prettyM-vir-native/project/.lake/build/bin/prettyMSliceBench \
  --vir-wasm web/public/vir-upstream.wasm \
  --vir-irpkg benchmarks/browser/_artifacts/hillclimb/prettyM-vir-native/prettyM-vir.irpkg \
  --emscripten-package benchmarks/browser/_artifacts/hillclimb/prettyM-emscripten \
  --fir-package /path/to/fir-prettyM-package \
  --out benchmarks/browser/_artifacts/hillclimb/prettyM-sweep-nested

# Isolated attribution profiles (V8 inspector or perf)
node benchmarks/browser/slices/hillclimb.mjs profile \
  --slice prettyM --backend fir-native --case nested-512@W80 --profile-rounds 100 \
  --fir-package /path/to/fir-prettyM-package \
  --out benchmarks/browser/_artifacts/hillclimb/prof-prettym-fir

# --- illuminate artifact prep & native/VIR parity + sweep ---
# 1. Build illuminate VIR .irpkg + native illuminateSliceBench binary:
node benchmarks/browser/slices/illuminate/run-vir-parity.mjs \
  --illuminate benchmarks/browser/_sources/illuminate-upstream \
  --vir-root . \
  --out benchmarks/browser/_artifacts/hillclimb/illuminate-vir-native
#    -> produces illuminate-vir.irpkg and project/.lake/build/bin/illuminateSliceBench

# 2. Parity (5-case SVG suite) & execute-phase sweep (add --fir-package DIR --fir-runtime PATH when available):
node benchmarks/browser/slices/hillclimb.mjs parity \
  --slice illuminate --backends native,vir --study suite \
  --native-bin benchmarks/browser/_artifacts/hillclimb/illuminate-vir-native/project/.lake/build/bin/illuminateSliceBench \
  --vir-wasm web/public/vir-upstream.wasm \
  --vir-irpkg benchmarks/browser/_artifacts/hillclimb/illuminate-vir-native/illuminate-vir.irpkg \
  --out benchmarks/browser/_artifacts/hillclimb/illuminate-parity

node benchmarks/browser/slices/hillclimb.mjs sweep \
  --slice illuminate --timing-phase execute --backends native,vir \
  --kind grid --sizes 12,48,192 --warmup 2 --repeats 5 \
  --native-bin benchmarks/browser/_artifacts/hillclimb/illuminate-vir-native/project/.lake/build/bin/illuminateSliceBench \
  --vir-wasm web/public/vir-upstream.wasm \
  --vir-irpkg benchmarks/browser/_artifacts/hillclimb/illuminate-vir-native/illuminate-vir.irpkg \
  --out benchmarks/browser/_artifacts/hillclimb/illuminate-sweep-grid
```
