# Binding Tooling and Shipped Inventory

This guide documents VIR's TypeScript-to-Lean binding pipeline, configuration
format, interactive binding explorer, and standalone type-anchor fixture.
For the exact TypeScript-to-Lean translation and modality rules, see
[BINDING_MODALITIES.md](BINDING_MODALITIES.md).

The inventory is an implementation report, not a promise of official support
for every listed binding. See [support scope](../SUPPORT.md): DOM, React,
Infoview, and broad generated JS conveniences remain experimental even when
shipped and tested.

## Explorer Projections

The generated binding explorer (`build/bindings/index.html`, backed by
`build/bindings/report.json`) presents three projections of one machine report:

- **Upstream reference:** follows the configured upstream TypeScript hierarchy
  and shows only confirmed Lean correspondences as bindings (name-based
  candidates remain labeled unconfirmed).
- **Shipped VIR surface:** reverse-maps every generated host boundary,
  including TypeScript-derived operations, upstream adapters, VIR-owned
  protocols, and local contracts, with each row's evidence class, generated
  policy, provider, public Lean entry point, and compiled call path.
- **Author actions:** lists actionable generator, annotation, identity,
  type-translation, and policy items with their diagnostic code, evidence, and
  required next step. Unselected upstream entries (`not-selected`) and
  explicitly `unsupported` entries are documentation/roadmap coverage, not
  errors or author actions.

Convenience wrappers and arbitrary Lean helpers are downstream Lean APIs, not
upstream bindings; they do not contribute to upstream coverage.

## Fidelity Contract

`npm run check:bindings` enforces six mechanical claims:

1. Every row comes from elaborated declarations and compiled IR metadata, not
   source-text matching.
2. Lean revalidates every host signature against `Vir.Compiler.HostValidation`
   ([host import boundaries](../reference/IRPKG_FORMAT.md#host-import-boundaries)).
3. Conversions for other ordinary Lean values use
   `@[vir_js_explicit_conversion]`.
4. Every declared target has a matching key in a shipped browser/React,
   environment-neutral Node, or runtime-intrinsic provider map, and every
   provider key has a compiled declaration (provider-only keys fail).
5. Public Lean-to-target links come from transitive references in compiled IR
   and carry their concrete call paths.
6. Reviewed writable TypeScript properties decompose into named `get` and `set`
   operations (only `get` for `readonly`). Each either names one host target
   and one canonical public Lean declaration, or records an explicit
   `{ "missing": true, "note": "..." }` coverage gap.

**Guarantee boundary:** Provider reconciliation proves target-name presence
only. It does not inspect raw provider argument handling, retention, callback
leases, result adoption, or cleanup, nor does it prove full upstream parity.
`report.json`'s `boundaryAnalysis` object keeps semantic contract claims
distinct from separately tested runtime behavior.

## Terminology and Dispositions

Each API group (historically keyed `roots` in config JSON) groups upstream
entry points, public Lean APIs (executable declarations reaching at least one
host target), and host targets. Each upstream member carries four independent
facts:

| Field | Values | Meaning |
| --- | --- | --- |
| Semantic coverage | `preserving`, `adapter-only`, `unreviewed`, `local-contract`, `candidate`, `not-provided` | Computed from the member's generated operations; `unreviewed` dominates mixed coverage, then `adapter-only` (labeled **includes semantic adapters**). Provider presence never promotes an unreviewed or changing operation to `preserving`. |
| Provenance | direct TS lowering, reviewed protocol, automatic candidate, annotation, none | Source of upstream-correspondence evidence (distinct from declaration provenance: all shipped host declarations are generated). |
| Disposition | `generated`, `adapted`, `needs-annotation`, `unsupported`, `not-selected` | Actionable state. Every `unsupported` entry specifies `symbol` or `surface` scope. |
| Evidence status | `derived`, `protocol-linked`, `contract-linked` | `derived` = direct TypeScript operation; `protocol-linked` = reviewed upstream adapter; `contract-linked` = repository-local declaration contract. |

## Landing Gates for Binding Changes

1. **Reproducible generation:** Checked-in `Vir/**/Generated*.lean` and
   `web/src/host/generated/` match pinned declarations, ABI policy, and
   annotations (`npm run check:lean-bindings`).
2. **Boundary representation safety:** `HostValidation` accepts the signature;
   ordinary bindings perform no implicit Lean/JS conversion.
3. **Operation identity:** Config selects one upstream operation and host
   target; writable properties map `get` and `set` independently.
4. **Runtime dispatch presence:** Every target has a shipped provider key and
   no provider key is orphaned. Exact TypeScript member accesses and reviewed
   protocols with a declared `access` emit generated providers under
   `web/src/host/generated/`; other providers remain handwritten and separately
   tested.
5. **Explicit exceptions:** Deviations and protocols live in structured
   configuration records with declared upstream relations; handwritten
   `@[vir_js]` host declarations are rejected.
6. **Compiled reachability:** Every shipped target is reachable from a public
   Lean declaration; focused runtime/browser tests cover lifecycle semantics.
7. **Semantic classification:** Every operation is classified as `preserving`,
   `changing`, `unreviewed`, `vir-owned`, or `local-contract`. Preserving
   claims cover both success and failure paths; changing contracts are exposed
   as explicit adapters.

## Library Configuration

Each binding library owns a `*.bindings.json` config validated by
`scripts/bindings/binding-config.mjs` against `Vir/bindings.schema.json`:

- `Vir/Browser.bindings.json`
- `Vir/Js.bindings.json`
- `Vir/React.bindings.json`
- `Vir/Infoview/Panel.bindings.json`
- `Vir/Infoview/Client.bindings.json`

Small provenance-bearing TypeScript extracts are pinned where full package
installation is unnecessary:

- `Vir/Infoview/RpcSession.contract.d.ts` (from `@leanprover/infoview-api`)
- `Vir/Infoview/Editor.contract.d.ts` (selected editor members, checked against
  pinned infoview packages by TypeScript tests)

Rules enforced across the descriptor generator, Lean generator, and explorer:

- External groups name declaration files and upstream entry points; internal
  groups declare no external parity contract; external groups count VIR-owned
  targets separately under `noParityTargets`.
- Groups may mix direct TypeScript mappings and reviewed protocols during
  incremental migration; adding a direct mapping does not hide remaining
  protocol links.
- Generation rejects unknown schema fields, unowned modules, targets assigned
  to zero or multiple groups, stale selectors, mapping/operation mismatches,
  and unclassified public accessor aliases.

## Data Flow and Commands

```text
TypeScript declarations + *.bindings.json + ABI profile + exceptions
  -> generated binding operations -> Vir/**/Generated*.lean + web/src/host/generated/
compiled Vir + Vir.Infoview environments + shipped provider maps
  -> build/bindings/shipped-v1.coverage.json
  -> build/bindings/report.json + build/bindings/index.html
```

Common commands (all outputs under `build/` are ignored artifacts):

```bash
npm run generate:lean-bindings   # regenerate Vir/**/Generated*.lean and generated JS providers
npm run generate:bindings        # check generated Lean/JS + build inventory and explorer
npm run check:bindings           # generate:bindings + unit, Lean fidelity, inventory, explorer tests
```

To browse `build/bindings/index.html` with working source jumps:

```bash
python3 -m http.server 4178 --bind 127.0.0.1
```

Then open `http://127.0.0.1:4178/build/bindings/index.html`.
`build/bindings/shipped-v1.coverage.json` is the lower-level compiler/provider
reconciliation input and intentionally has no separate dashboard.

## Tooling Layout (`scripts/bindings/`)

Use root `npm run` scripts during routine work rather than invoking files under
`scripts/bindings/` directly:

- `generate-*`, `check-*`, `render-*`: thin CLI entry points delegating exit
  status/error formatting to `cli-main.mjs`; sibling library modules throw or
  return status without exiting the process. Shared helpers live in
  `tool-utils.mjs` and `scripts/repository-paths.mjs`.
- `binding-config.mjs`: sole schema + cross-field loader for
  `Vir/**/*.bindings.json`.
- `binding-modalities.mjs`: shared TypeScript-to-Lean policy boundary feeding
  Lean emission, generated docs, and explorer cards. It also validates
  `generation.throws`, the known failures repeated in the Lean documentation
  (see [BINDING_MODALITIES.md](BINDING_MODALITIES.md#documented-throws)).
- `provider-forwards.mjs`: emits checked-in providers under
  `web/src/host/generated/` for libraries opting in via `generation.providers`:
  exact TS member accesses without a special host marker and reviewed protocol
  `access` declarations using the ordinary `vir_js` marker (both require
  call-scoped retention, no active effect, and preserving or VIR-owned
  semantics; see [BINDING_MODALITIES.md](BINDING_MODALITIES.md#reviewed-protocol-operations)).
- `casts.mjs` and `nominal-views.mjs`: emit one VIR-owned cast operation per
  `generation.views.brands` entry and validate each brand getter against pinned
  declarations.
- Related directories: `web/tools/binding-explorer/` (static explorer UI),
  `tests/bindings/` (unit and end-to-end tests), `fixtures/type-anchors/`
  (standalone fixture inputs).

## Type-Anchor Fixture Tooling

Type anchors are a standalone fixture and debugging tool for comparing
arbitrary TypeScript descriptor shapes against compiler-produced Lean interface
descriptors. They are **not** part of shipped binding generation, coverage, or
the binding explorer.

Inputs live under `fixtures/type-anchors/` (`TypeAnchorFixture` module, roots
in [vir-v1.roots.txt](../../fixtures/type-anchors/vir-v1.roots.txt), aliases in
`vir-v1.aliases.json`); outputs go to ignored `build/type-descriptors/`.
Anchors select descriptors without applying binding policy. An optional `id`
sets a stable report fragment; duplicate IDs (including post-sanitization
collisions) fail validation.

```bash
npm run check:type-anchors
```

Individual debugging steps:

```bash
npm run generate:type-descriptors
npm run generate:lean-type-anchor-manifest
npm run compare:type-anchors
npm run render:type-anchors
npm run render:type-anchors:html
```

Comparison statuses (`exact`, `compatible`, `weak`, `missing`) describe
interface shapes only—not JS provider behavior, callback lifetime, ownership,
or semantic fidelity. Missing `null`-versus-`undefined` provenance and optional
TypeScript properties are always classified `weak`.
