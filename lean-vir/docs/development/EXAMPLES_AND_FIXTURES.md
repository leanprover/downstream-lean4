# Examples, tutorials, and fixtures

Place code by purpose—compiling a fixture into a browser package does not make
it a public example. See [HARNESS.md](../HARNESS.md) for check selection and
artifact prerequisites.

## Layout

- **Examples (`examples/`):** Standalone applications worth opening directly:
  [MergeSort.lean](../../examples/MergeSort.lean) (`SortDemo.sortArray` on the
  landing page), [HostInterop.lean](../../examples/HostInterop.lean) (minimal
  document title handshake), [Tamagotchi.lean](../../Vir/Examples/Tamagotchi.lean)
  + [ReactTamagotchiWidget.lean](../../examples/ReactTamagotchiWidget.lean), and
  [VirNativeInfoview.lean](../../examples/VirNativeInfoview.lean) (live goal
  panel with tagged `CodeWithInfos`, hover popups, and clipboard copy; see
  [its README](../../examples/VirNativeInfoview/README.md)).
- **Tutorials (`examples/tutorials/`):** Small copyable teaching projects:
  [Quickstart](../../examples/tutorials/quickstart/README.md) (supported
  application setup), plus experimental
  [ReactCounter.lean](../../examples/tutorials/ReactCounter.lean),
  [ReactProofWidgetHello.lean](../../examples/tutorials/ReactProofWidgetHello.lean),
  and [RpcReferenceWidget](../../examples/tutorials/RpcReferenceWidget.md).
- **Fixtures (`fixtures/`):** Conformance, regression, and stress cases
  ([Basic.lean](../../fixtures/Basic.lean), [ListOption.lean](../../fixtures/ListOption.lean),
  [Boundary.lean](../../fixtures/Boundary.lean),
  [InterfaceShapes.lean](../../fixtures/InterfaceShapes.lean),
  [RecursiveTypes.lean](../../fixtures/RecursiveTypes.lean),
  [HostInterop.lean](../../fixtures/HostInterop.lean),
  [LeanParserHeader.lean](../../fixtures/LeanParserHeader.lean),
  [Task.lean](../../fixtures/Task.lean) [synchronous resolved tasks only], and
  [fixtures/infoview/](../../fixtures/infoview) test servers). State the distinct
  contract each fixture protects; [fixtures/manifest.json](../../fixtures/manifest.json)
  owns the executable oracle catalog.

Ordinary applications follow [application setup](../guides/APPLICATION_SETUP.md)
rather than repository package catalogs.

## Adding repository packages and oracle fixtures

1. Register the module in `lakefile.lean` (public entrypoints and interface
   types; helpers may stay private).
2. Add `{ "module": "MyModule", "roots": ["MyModule.entry"] }` to the package's
   `targets` in [fixtures/browser-packages.json](../../fixtures/browser-packages.json)
   (`lakeTargets` for extra prerequisites; `packageOnly: true` for non-exported
   support roots).
3. For an oracle fixture, add its entry to `fixtures/manifest.json` and its
   `{ "source", "module" }` pair to the package's `fixtureInputs`.
4. Regenerate and validate with `npm run check:package` (inspect
   `build/generated/*.report.md`; see [HARNESS.md](../HARNESS.md#smallest-useful-check)
   and [PACKAGE_TOOLING.md](../reference/PACKAGE_TOOLING.md#generate-a-local-package-prepareirpkg) for local
   `/dev.html` loops).

Use `vir.call(name, ...args)` ([JS_RUNTIME_API.md](../reference/JS_RUNTIME_API.md#calls-and-manifest))
rather than adding per-function Wasm exports. For `@[vir_js]` imports, bind the
target in `hostBindings` ([LEAN_VIR_LIBRARY.md](../guides/LEAN_VIR_LIBRARY.md#packages-and-host-imports));
for closure diagnostics, see
[GENERATE_PACKAGE.md](../reference/GENERATE_PACKAGE.md#troubleshooting).

### Fixture catalog rules

- **Browser catalog (v2):** `fixtureInputs` uses explicit `{ "source", "module" }`
  pairs (registered under `VirBrowserFixtures` in `lakefile.lean`). Every
  manifest source must appear in **exactly one** package's `fixtureInputs`, and
  no compiled module may map to two sources (enforced by
  [browser-package-config.js](../../web/app/pages/browser-package-config.js)).
- **Oracle manifest (v1):** Validated by
  [fixture-manifest.mjs](../../fixtures/fixture-manifest.mjs). Each fixture has
  unique filename-safe `id`, `source`, `entry`, `result: { "type": "Nat" }`,
  optional `unsafe: true`, and optional non-empty `roots` (no duplicates or
  repeated `entry`). Repeated module selections union roots in first-seen order
  ([browser-package-plan.mjs](../../scripts/packages/browser-package-plan.mjs)).

## Fixture oracle and summary

[tests/fixtures/runner.mjs](../../tests/fixtures/runner.mjs) runs the host IR
interpreter (`import all`, `interpreter.prefer_native false`) as the default
oracle for Wasm execution. When valid target semantics intentionally differ
(e.g. 64-bit host vs wasm32 `USize`), `expect` must supply distinct decimal Nat
strings for `host` and `wasm` plus a non-empty `reason`. Workers default to
`max(1, floor(availableParallelism / 2))` (override via `VIR_FIXTURE_JOBS`).

Output `build/fixtures/summary.json` uses
[schema v2](../../tests/support/fixture-summary.mjs):

| Field | Meaning |
| --- | --- |
| `totals`, `id`, `entry`, `status`, `detail` | Pass/fail counts and per-case outcome. |
| `expectedHost`, `expectedWasm`, `expectationReason` | Explicit target overrides (`null` for default oracle). |
| `host`, `wasm` | Observed values (`null` when unavailable). |
| `timing` | `totalSeconds`, `hostSeconds`, `packageSeconds`, `wasmSeconds`. |
| `diagnostics` | `loadedDeclCount`, `importedDecls`, `nativeExterns`, `initGlobals`, `missingDecls`, `missingNativeExterns`, `unsupportedInitGlobals` (missing deps keep `{ name, via }`). |

## Known pretty-printer boundary

[FormatPretty.lean](../../fixtures/FormatPretty.lean) and `/format.html`
exercise `Std.Format.pretty`, **not** `Lean.PrettyPrinter.ppExpr`. Full
`ppExpr` pulls in `Lean.Meta` / `Kernel.Environment` async `Task`/`IO.Promise`
paths (`Environment.checked`, `addConstAsync`, `AsyncConsts.findRecTask`) that
are outside the synchronous `Std.Format.pretty` runtime boundary. See
[UPSTREAM_BOUNDARY.md](../reference/UPSTREAM_BOUNDARY.md#explicit-limitations)
and [API_COVERAGE.md](../API_COVERAGE.md).
