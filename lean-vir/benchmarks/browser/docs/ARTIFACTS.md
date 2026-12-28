# Source artifact builds & artifact sets

`artifact-builds.json` is the single authority for exact producer/workload Git
revisions, component adapters, expected files, and artifact-set identities.
`examples/<id>/example.json` declares VIR targets and exports; `tests.json`
binds each variant to its canonical build. Documentation does not duplicate
changing source pins.

## Workspace layout

All generated state stays inside ignored directories within `benchmarks/browser/`:

```text
_sources/               clean detached Git checkouts per catalog role (or pages/<build>/)
_artifacts/
  seed/                 validated producer outputs before packing
  builds/<id>/BUILD.json portable source-build receipt (no local paths)
  pack/<set-id>/        normalized tar assembly directory
  releases/             ignored deterministic tar, manifest & candidate lock
  downloads/            verified archive cache
  sets/<set-id>/        verified extracted immutable sets
  candidates/<id>/upload/ short-lived CI diagnostic payload
artifacts/<example-id>/ atomically staged example payload (siblings preserved)
```

## Resolving sources & toolchains

Materialize clean detached checkouts for a build into `_sources/` (refuses to
dirty, switch, or reuse mismatched checkouts):

```sh
npm run artifacts:sources -- prettyM
npm run artifacts:build -- --list
npm run artifacts:build -- prettyM --toolchain /path/to/lean-fir --plan
```

- Unnamed `--toolchain` selects `fir`; pass `--toolchain fir=PATH --toolchain vir=PATH`,
  `--checkout ROLE=PATH`, ignored `toolchains.local.json` (`--toolchain-config`
  or `VIR_BENCH_TOOLCHAIN_CONFIG`).
- Precedence: `--checkout` > `--toolchain` > config `checkouts` > config
  `toolchains` > `_sources/<role>`.
- Every selected checkout must be a clean Git root at the exact catalogued
  commit. Add `--prepare` on fresh checkouts to install producer toolchains
  (npm cache defaults to `_artifacts/npm-cache`; `VIR_ESBUILD` and
  `WASI_SDK_PATH` allow offline preinstalled overrides).
- When this repository owns both the catalog and a producer, commit the
  producer change first, then pin that exact reachable commit in
  `artifact-builds.json` in a second commit.

## Producer contract (`browser-benchmarks/source-package/v1`)

Each component is a self-contained pair `(leanVersion, boundedRuntime × workload)`
(different components need not share one Lean version; no Lean heap values
cross between backends). Every producer receives verified clean checkouts and a
fresh output path, and must:

1. build only from those commits and its pinned toolchain;
2. emit declared regular files, adapters (measured as part of marshal/decode),
   metadata, and `SHA256SUMS`; and
3. pass its own package-local smoke/differential checks before exiting 0.

Two adapter routes exist:
- **Standard `vir`:** resolves `packageRef` from `example.json` and runs
  `lake exe vir_irpkg` once; validated via this app's read-only package reader.
- **Generic `package-command`:** invoked as
  `producer --output OUTPUT --checkout ROLE=PATH ... --package COMP=PATH ...`
  (entry paths are relative to the producer's pinned commit; used by FIR,
  `lean-zip`, and `illuminate`).

`BUILD.json` records catalog/example/test-package digests, commits, adapters,
and file hashes without machine-local paths.

## Packing, verification & CI candidate lifecycle

There is **no committed accepted-lock or promotion phase**. Candidate locks are
ephemeral local integrity records used to re-import the just-built archive:

```sh
npm run artifacts:pack -- --build prettyM
npm run artifacts:fetch -- \
  --lock _artifacts/releases/<set>.lock.json \
  --archive _artifacts/releases/<set>-<digest>.tar
npm run test:unit
npm run test:example -- prettyM default
```

Or run the full end-to-end candidate pipeline (build → pack → fetch → unit +
differential tests → `_artifacts/candidates/<id>/upload/`):

```sh
npm run artifacts:candidate -- prettyM --prepare
```

- **Deterministic tar:** sorted regular files only, mode `0644`, UID/GID `0`,
  timestamp `0`. Packer verifies `BUILD.json` against `_artifacts/seed/` before
  packing.
- **Strict verification (`artifacts:fetch`):** verifies archive size and
  SHA-256 before extraction; rejects absolute paths, `..`, backslashes,
  duplicates, links, non-regular entries, undeclared files, manifest/checksum
  mismatches; requires every member under `<example-id>/`; atomically replaces
  only `artifacts/<example-id>/` with the verified `ARTIFACT_SET.json`
  (preserving sibling examples).
- **CI:** `.github/workflows/example-candidate.yml` runs the candidate matrix
  on PRs/dispatches and uploads short-lived payloads. On `main`, the Pages
  workflow builds and validates every active canonical example in isolated
  `_sources/pages/<build>/` directories and deploys the admitted static site.
