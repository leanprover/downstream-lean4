# VIR Surface and Boundary Analysis

The surface analyzer reports which Lean functions have a complete static IR
dependency closure under VIR's runtime policy, along with terminal blockers.
JSON is the authoritative versioned artifact; Markdown and the browser explorer
are views of the same data.

## What the analysis counts

Starting from each root, the analyzer follows transitive IR references until
satisfied or blocked by:
- `missingExtern`: extern absent from VIR's native capability table;
- `incompatibleExtern`: same-named capability with a different target IR ABI;
- `missingDecl`: referenced IR absent from the captured environment;
- `unsupportedInitGlobal`: unsupported initializer-backed global.

Registered native externs are graph nodes that may contribute further Lean
dependencies. `@[vir_js]` externs count as host boundaries (static analysis
does not verify browser provider presence, package encoding, JS-callable types,
linking, or runtime execution).

- **Public constants** excludes private, boxed, and compiler-generated IR;
  **all IR** includes everything.
- Aggregate totals assign each blocked function one deterministic primary
  blocker (shortest path, then lexical name). Exact-target reports also record
  the complete terminal blocker set per root and distinguish root-reachable
  nodes from VIR capability support nodes.

| Scope | Use it for | Blocker data |
| --- | --- | --- |
| Installed libraries (`Init`, `Lean`, `Std`, `Lake`) | Broad coverage | One primary blocker per blocked root |
| Exact target (including another Lean toolchain) | Real entrypoints | Complete terminal blocker set per root |

## Run an analysis

```bash
npm install
lake build vir_surface
```

### Installed libraries (current toolchain)

```bash
npm run analyze:surface -- \
  build/vir-surface/lean-libraries.json \
  build/vir-surface/lean-libraries.md
```

Filter to specific modules/roots with `--module Lean.Meta.Basic --root Lean.Meta.mkFreshExprMVar`
(or local source via `--source FILE --source-module MODULE` with built imports on
`LEAN_PATH`).

### Target project on its own Lean toolchain

```bash
npm run analyze:target-surface -- \
  --project /path/to/project \
  --source Library/Entry.lean \
  --module Library.Entry \
  --root Library.Entry.main \
  --output-prefix build/vir-surface/library-entry
```

Repeat `--root` for multiple entrypoints (build the target project's imports
first). The target exporter uses the project's `lake env lean` (no cross-version
olean loading) and writes `.graph.json` (captured IR), `.json` (full analysis),
and `.md` (summary + terminal frontier). Reports record both Lean identities
plus source, captured-graph, and root-reachable SHA-256 hashes (using
project-relative paths so checkout locations stay out of hashes).

To include client-native externs, set `VIR_NATIVE_EXTERN_MANIFEST=/path/to/manifest.json`
or pass `--native-extern-manifest FILE` (static analysis only; does not compile
or link providers).

## Render the browser explorer

```bash
npm run render:surface -- \
  build/vir-surface/library-entry.json \
  build/vir-surface/explorer/library-entry
python3 -m http.server 4173 --directory build/vir-surface/explorer
```

For multi-report collections, pass `--collection` to each `render:surface` call
and generate a landing index (complete-frontier comparisons include only
exact-target reports):

```bash
npm run render:target-surface-index -- \
  build/vir-surface/explorer \
  lean "Lean libraries" build/vir-surface/lean-libraries.json \
  app "App entrypoints" build/vir-surface/library-entry.json
```

`npm run build:analysis-site` builds the deployed surface + size explorers (also
included in `npm run build:site`).

The Wasm probe places Lean objects under `build/upstream-probe/obj/lean/`
using paths relative to the Lean source tree. The size explorer joins these
paths to native archive sources before comparing function symbols. Repeated
archive member names follow Lean's build order for context. The explorer
rejects them for Wasm comparisons because order alone cannot prove identity.
Object sizes include code compiled into the same translation unit, including
VIR session code in the interpreter object. Moving
`LEAN4_SRC` leaves those paths unchanged. Rebuild the probe and its link map
together with `npm run probe:upstream` before using the explorer with older
build outputs.

## Measure Wasm size impact

Primary-blocker counts measure pressure, not bytes. Size probes require
`npm run setup` (WASI SDK) and report stripped release-Wasm raw and
deterministic-gzip deltas against the measured baseline:

```bash
npm run analyze:frontier-size -- \
  --output-prefix build/frontier-size-costs/example \
  Float.add Float.beq
```

Or measure a cluster together via `--plan /tmp/frontier-plan.json` (linker GC
and compression make costs non-additive):

```json
{ "version": 1, "candidates": [{ "id": "float-core", "names": ["Float.add", "Float.beq"] }] }
```

Attach costs when rendering: `npm run render:surface -- ... --frontier-costs build/frontier-size-costs/example.json`.

## Compare runtime experiments

```bash
npm run compare:surface -- \
  control.json candidate.json \
  build/vir-surface/delta.json \
  build/vir-surface/delta.md
```

Requires matching report version, Lean git hash, modules, declaration universe,
and (for exact targets) source and root-reachable graph hashes. Only
`newlyRunnable` is an exact unlock count (removing a primary blocker can expose
another).

See [HARNESS.md](../HARNESS.md#runtime-browser-and-analysis-work) for
`test:surface` and `test:surface:browser`.
