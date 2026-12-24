# `scripts/`

Repository-local build, packaging, analysis, and maintainer tooling behind the
stable `npm run` commands in [package.json](../package.json). Application
authors follow [application setup](../docs/guides/APPLICATION_SETUP.md) and do
not run these scripts.

## Directory layout

- **Root utilities:** repo setup (`fetch-lean-source.sh`, `install-wasi-sdk.sh`,
  `install-wasm-engines.sh`, `build-upstream-probe.sh`, `build-infoview-widget.mjs`),
  diagnostics/guards (`doctor.mjs`, `quiet-run.mjs`, `check-api-coverage.mjs`,
  `check-docs.mjs`), release/CI helpers (`publish-sdk-release.sh`,
  `release-tag.mjs`, `nightly-toolchain.mjs`, `wasm-build-identity.mjs`,
  `pr-message.sh`, `mailbox.mjs`), and shared helpers (`process-utils.mjs`,
  `file-utils.mjs`, `json-utils.mjs`, `timing-utils.mjs`, `repository-paths.mjs`).
- `analysis/`: surface analysis, frontier-size measurement, Wasm size reports,
  and static explorer rendering ([SURFACE_ANALYSIS.md](../docs/development/SURFACE_ANALYSIS.md)).
- `bindings/`: TypeScript-to-Lean binding generator (`Vir/**/*.bindings.json` →
  `Vir/**/Generated*.lean` + `web/src/host/generated/`), shipped-bindings
  explorer, and type-anchor checks (`npm run generate:bindings`,
  `npm run check:bindings`; see
  [BINDING_TOOLING.md](../docs/development/BINDING_TOOLING.md) and
  [BINDING_MODALITIES.md](../docs/development/BINDING_MODALITIES.md)).
- `native/`: native extern registry, wrapper inventory, IR codec tags, and
  object-ABI linker flags ([native/README.md](native/README.md)).
- `packages/`: loose `.irpkg` generation, demo catalogs, SDK/local archives,
  and pinned external producers ([packages/README.md](packages/README.md)).
- `resources/`: maintainer runtime-pack bundling and publication
  (`pack-runtime.mjs`, `npm run package:runtime`).

Tests live under `tests/`, benchmarks under `benchmarks/harness/`, and
validation recipes in [HARNESS.md](../docs/HARNESS.md).
