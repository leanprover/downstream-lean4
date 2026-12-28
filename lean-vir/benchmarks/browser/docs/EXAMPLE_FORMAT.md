# Benchmark example format

Each benchmark example is a self-contained directory under `examples/<id>/`
with no shell commands, local paths, generated binaries, or shared-shell UI
coupling (build revisions and artifact assembly live in
[ARTIFACTS.md](ARTIFACTS.md)):

```text
examples/<id>/
  example.json      # browser-benchmarks/example v1
  tests.json        # browser-benchmarks/example-tests v1
  controller.mjs    # browser-benchmarks/controller/v1 ESM module
  app.* / backends/ # workload-specific runners & adapters
```

Validate descriptors, schemas (`example.schema.json`, `tests.schema.json`),
controller exports, and declared studies with:

```sh
npm run examples:check
```

## `example.json` (`browser-benchmarks/example` v1)

```json
{
  "schemaVersion": 1,
  "kind": "browser-benchmarks/example",
  "id": "client-example",
  "title": "Client example",
  "summary": "VIR and JavaScript comparison",
  "lifecycle": "candidate",
  "packages": [
    { "id": "main", "target": "Client/Benchmark.lean", "exports": ["Client.Benchmark.run"] }
  ],
  "controller": "examples/client-example/controller.mjs",
  "testPackage": "examples/client-example/tests.json"
}
```

Lifecycle values: `active` (runnable canonical set), `candidate` (in
integration), `rehearsal` (`build: null`, local only), `queued` (validator-visible,
hidden from catalog, `build: null`), `archived` (hidden, provenance only).

## `tests.json` (`browser-benchmarks/example-tests` v1)

Declares selectable variants (first variant is `default`, selected in the
shared header via `?example=<id>&variant=<id>`), each with its canonical
`build` ID, differential `tests` (`oracle: "js"` or `null`), and `benchmark`
entry point:

```json
{
  "schemaVersion": 1,
  "kind": "browser-benchmarks/example-tests",
  "example": "client-example",
  "variants": [
    {
      "id": "default",
      "title": "Default renderer",
      "build": "client-example",
      "tests": [{ "id": "quick-parity", "study": "smoke", "oracle": "js", "backends": ["js", "vir", "native"], "data": { "cases": [] } }],
      "benchmark": { "study": "suite", "data": { "studies": ["differential", "scaling"] } }
    }
  ]
}
```

Run a variant end-to-end with `npm run example -- <id> <variant> --materialize --prepare`
(or `--plan` / `--test-only`; see [ARTIFACTS.md](ARTIFACTS.md) for CI matrix
discovery and `--deploy EXAMPLE=VARIANT` static-site admission, which currently
requires single-variant test packages).

## Controller boundary (`browser-benchmarks/controller/v1`)

`controller.mjs` is an ES module checked against
[`examples/controller-contract.d.ts`](../examples/controller-contract.d.ts) and
[`examples/controller-contract.mjs`](../examples/controller-contract.mjs):

```js
export const view = { /* controls, bootstrap.classicScripts, artifactScripts */ };
export async function loadExample(context) {
  return {
    ready,         // Promise<{ readyCount, backendCount }>
    getBackends(),
    runStudy(studyId),
    dispose() {},  // optional
  };
}
```

- `context` supplies `example`, `variant`, `testPackage`, and `artifactBaseUrl`
  (`artifacts/<id>/`; also exposed as `globalThis.__benchmarkExampleContext`
  for classic scripts). `classicScripts` resolve from app root;
  `artifactScripts` resolve from `context.artifactBaseUrl` (do not repeat
  `artifacts/<id>/`).
- `runStudy()` returns the workload's source report containing non-empty string
  `kind`, boolean `passed`, and unique non-empty string `backendIds`. The
  shared shell adapts common shapes (scenarios, scaling `dimensions[].points`,
  retained-memory points, workload cells) to the shared filter, chart, and
  table without mutating downloadable source JSON. Examples may add specialized
  detail views on top.
