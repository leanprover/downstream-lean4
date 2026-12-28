# Performance

See [HARNESS.md](../HARNESS.md) for setup and artifact prerequisites.

## Benchmark layers in this repository

Keep the three measurement surfaces distinct:

1. **VIR-internal runtime & ABI harness (`benchmarks/harness/`):** `npm run bench`,
   `bench:paired`, `bench:env-lookup`, and `bench:startup` measure VIR runtime,
   codec, and interpreter regressions between VIR checkouts/builds.
2. **Cross-backend compiler hill-climbing slices (`benchmarks/browser/slices/`):**
   Node-first upstream-direct slices (`lean-zip`, `prettyM`, `illuminate`) and
   `slices/hillclimb.mjs` run `native`, `emscripten`, `vir`, and `fir` against
   the same pinned upstream Lean repositories, emitting `lean-profile-review-alpha`
   manifests and observation JSONL directly consumable by `lean-profile-skill`'s
   `build_review.py` (plus a `run` driver for `compare_commands.py`). See
   [benchmarks/browser/slices/README.md](../../benchmarks/browser/slices/README.md).
3. **Frozen browser catalog (`benchmarks/browser/examples/`):** Playwright and
   GitHub Pages browser/DOM benchmarks with immutable pinned artifact sets. See
   [benchmarks/browser/README.md](../../benchmarks/browser/README.md).

## Shared measurement & comparison rules

- **Comparison identity:** Saved reports (`lean-vir.bench.v1`,
  `environment-lookup-v2`) record Node/V8/platform/CPU identity, Lean
  toolchain, Wasm build profile, and SHA-256 hashes of every loaded Wasm,
  package, and harness module. `bench:compare` and `bench:paired` reject
  mismatched identities before reporting deltas.
- **No overwrites & checksums:** Output paths are never overwritten; every
  benchmark checks exact result parity/checksums (semantic failures invalidate
  any timing claim).
- **Non-additive phases:** Structured `{ checksum, phases }` results (e.g. from
  `runtime.callTimed(...)`) record independent per-phase medians; overlapping
  phases (`hostMs` inside `executeMs`) need not sum to median `totalMs`.

## General JS runtime benchmark (`npm run bench`)

Compares the JS runtime against the host Lean IR baseline, caching built inputs
under `.perf-artifacts/vir-bench-cache` keyed by commit + effective tool/build
key (timings are always freshly measured).

```bash
npm run bench -- --json build/perf/current.json
npm run bench -- --no-build --filter format- --json build/perf/format.json
```

Cache flags: `--no-artifact-cache`, `--artifact-cache DIR`,
`--refresh-artifact-cache`, `--no-build`. Compare two saved reports with:

```bash
npm run bench:compare -- build/perf/before.json build/perf/after.json
```

### Reading the rows

| Question | Compare |
| --- | --- |
| Runtime / ABI / shim regressions across checkouts | `npm run bench:paired` (even `--repeat` for balanced AB/BA passes) |
| Pure interpreter cost | `fib` / `sort` rows vs host Lean IR baseline (or `npm run bench:engines` across WASI engines) |
| Call-dispatch overhead | `resolveEachCall` vs `cachedSlot` in `branchAndSub` |
| Boundary lowering/lifting cost | `lower` vs `wasm` in `base-*` and `format-*` rows |

Note: Node benchmarks have no DOM or React; React performance requires a browser
workload. See [benchmarks/README.md](../../benchmarks/README.md) for the row
catalog and [DEVELOPER_GUIDE.md](../DEVELOPER_GUIDE.md#managed-runtime-composition)
for immutable layout-plan caching.

### Paired checkout comparisons (`bench:paired`)

```bash
npm run bench:paired -- --repeat 6 --out build/perf/general-abba \
  ../vir-main ../vir-feature
npm run bench:paired -- --npm-script bench:env-lookup --repeat 6 \
  --bench-arg=--iterations=500 --bench-arg=--samples=9 \
  --out build/perf/env-lookup/abba ../vir-baseline ../vir-candidate
```

Runs alternating AB/BA passes into a fresh output directory, writing per-run
reports + `schedule.json` and printing aggregate medians and per-pass deltas.

## Runtime startup in Node (`bench:startup`)

Measures cold Wasm compile (once per process) plus per-iteration fresh runtime
creation (`factory.createRuntime`), manifest preflight/checksum, first call,
and disposal (`--warmup 5 --samples 15` defaults):

```bash
npm run build:demo:release
npm run bench:startup -- --json build/perf/startup-fib.json
npm run bench:startup -- --package demo-host --json build/perf/startup-host.json
```

Measure upstream package generation timing separately with:

```bash
npm run generate:package -- --package fixtures-basic --package demo-host --copy-public
```

## Environment lookup & CPU profiling (`bench:env-lookup`)

Focused `environment-lookup-v2` workload calling
`Vir.Fixtures.ExprPrinter.exprCoverageScore` in `fixtures-lean.irpkg` (≥1,000
declarations; execution row excludes load/init/slot-resolution; separate
fresh-instance package-load row):

```bash
npm run bench:env-lookup -- --json build/perf/env-lookup/current.json
```

Capture diagnostic CPU profiles against the unstripped `vir-upstream.dev.wasm`
companion (marked diagnostic; never before/after timing evidence):

```bash
npm run bench:env-lookup -- \
  --cpu-profile build/perf/env-lookup/current.cpuprofile \
  --json build/perf/env-lookup/current-profiled.json

node --cpu-prof --cpu-prof-dir=build/perf/codecs \
  tests/runtime/object-codec-scaling-smoke.mjs \
  --wasm web/public/vir-upstream.dev.wasm --runs 5
```

To compare two frozen Wasm build modes in one process (alternating control and
candidate per round with GC outside timed windows):

```bash
npm run bench:env-lookup:wasm-pair -- \
  --json build/perf/env-lookup/wasm-pair.json \
  build/control/vir-upstream.wasm build/candidate/vir-upstream.wasm
```

Use median per-round candidate/control ratio as the headline. See
[UPSTREAM_BOUNDARY.md](../reference/UPSTREAM_BOUNDARY.md#real-ir-and-declaration-lookup).

## Browser benchmark catalog & PrettyM screen

- **Standalone browser benchmark catalog:** Lives under `benchmarks/browser/`
  (served on Pages at `/lean-vir/benchmarks/`), comparing `Std.Format.prettyM`
  and client workloads independently of the VIR site. Root convenience scripts
  use `bench:browser:*`; see
  [benchmarks/browser/README.md](../../benchmarks/browser/README.md).
- **Published Slides `PrettyM` A/A screen (`bench:prettym`):** Runs two
  independent instances of an already-published Slides site against a native
  corpus and unchanged `pretty.js` adapter (checks exact native text + BigInt
  tags; never rebuilds Lean/Wasm):

```bash
npm run bench:prettym -- \
  --site /path/to/prepared-site \
  --corpus /path/to/native-corpus.json \
  --adapter /path/to/client/web-lib/panel/pretty.js \
  --output build/perf/prettym-check --check
```

Omit `--check` (with a fresh `--output` directory, optionally `--reverse --repeats N`)
to collect calibrated A/A timings; see `npm run test:bench` for harness unit
tests.
