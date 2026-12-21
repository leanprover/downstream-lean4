# Tests

This directory owns test-only harness code and focused contract tests. Run
stable `npm run test:*` commands from the repository root; see
[HARNESS.md](../docs/HARNESS.md#smallest-useful-check) for prerequisites and
focused check selection.

- `benchmarks/` — benchmark harness unit tests.
- `bindings/` — unit tests and smokes for `scripts/bindings/` (explorer & type anchors).
- `browser/` — Chromium CDP page-smoke runner and browser-only helpers.
- `fixtures/` — Lean host-oracle vs Wasm runner and manifest contracts (authored fixtures live in root `fixtures/`).
- `infoview/` — widget/live-module smokes, real-server RPC & shell-lifetime browser checks, and LSP/Chromium harness.
- `mailbox/` — local agent mailbox protocol and CLI contracts.
- `native/` — native registry contracts and client native-extern manifest smoke.
- `packages/` — package config, artifact layout, C++ IR builders, Lake facets, and external-client producers.
- `resources/` — resource descriptor, pack framing, admission, acquisition, caching, Quickstart, and browser/worker loading tests (`test:resources:*`, `test:quickstart*`).
- `runtime/` — JS runtime smoke runner (`test:runtime:unit` runs artifact-free), focused smokes, and Wasm feature probes.
- `surface/` — surface-analysis and report-rendering tests (`scripts/analysis/`).
- `support/` — helpers shared only by test suites.
- `upstream/` — end-to-end upstream interpreter smoke test.

## Adding Lean package tests

- Use `tests/support/module-project.mjs` (`createRuntimeModuleProject` for
  runtime tests) for temporary Lake projects. Supply explicit module names,
  visibility, and compile-time imports; pair `env()` with `directory` as `cwd`,
  build only needed roots, and clean up scratch dirs.
- Keep compilation failures separate from package failures, and put independent
  negative cases in separate modules (`meta import Vir.Attributes` / `Vir.Host`
  for isolated marker/host tests).
- Fixture oracle drivers use `import all` + `interpreter.prefer_native false`
  and reuse compiled `vir_irpkg` rather than `lean --run` per fixture.
- After editing shared module-project helpers, run `npm run test:fixtures:unit`,
  `npm run test:runtime -- module-project package-generation`, and the fixture
  oracle suite.
