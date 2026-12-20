# Benchmarks

Performance campaigns and measurement harnesses for Lean VIR. Use the stable
`npm run bench*` commands from the repository root; see
[PERFORMANCE.md](../docs/development/PERFORMANCE.md) for measurement workflows
and comparison identity rules.

- `harness/` — Node and Wasm runtime benchmark runners, paired AB/BA checkout
  comparisons, and artifact-cache helpers (unit tests live in
  `tests/benchmarks/`; shared host workload inputs in `fixtures/js/`).
- `browser/` — standalone browser benchmark catalog and Pages benchmark app
  ([browser/README.md](browser/README.md)).
- [NATIVE_CODECS.md](NATIVE_CODECS.md) — focused native `runtime.call` codec
  comparison screen consuming frozen SDK/package pairs.
- [PrettyM A/A screen](../docs/development/PERFORMANCE.md#browser-benchmark-catalog--prettym-screen)
  — correctness and timing-variability check against an already-published Slides
  site, adapter, and native corpus.
