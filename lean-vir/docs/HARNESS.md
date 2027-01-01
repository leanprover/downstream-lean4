# Harness

This guide covers maintainer setup, generated artifacts, check selection, and
CI. Start with [README.md](../README.md) to use VIR,
[DEVELOPER_GUIDE.md](DEVELOPER_GUIDE.md) for implementation maps, or
[tests/README.md](../tests/README.md) to add a test.

## Setup

```bash
npm install
npm run setup
npm run doctor
```

`setup` runs `fetch:lean`, `install:wasi`, and `build:demo` using the upstream
Lean checkout matching `lean-toolchain` under `third_party/lean4-src/`. `doctor`
fails on missing prerequisites and warns if Chromium is unavailable.

- Always refresh JS, Wasm, and site/SDK outputs together after updating VIR;
  mixed-revision JS and Wasm are unsupported
  ([matching runtime assets](reference/JS_RUNTIME_API.md#matching-runtime-assets)).
- Wasm build env overrides: `VIR_WASM_INITIAL_MEMORY` (default 4 MiB),
  `VIR_WASM_STACK_SIZE` (default 1 MiB), `VIR_WASM_JOBS` (1..999; default up to
  8 workers bounded by CPU and 256 MiB free RAM per worker; link order is
  deterministic).
- Size explorer requires GNU `objdump`, `readelf`, and `c++filt`.

## Toolchain Upgrades

Compare affected adapters against the new Lean tree, refresh immutable source
links, update `vir-resources/compatibility.json`, rebuild artifacts, and
qualify a runtime for the exact compiler + VIR revision while preserving content
identities.

### Catalog Migration Roadmap

1. Qualify interpreter, native, and Wasm boundaries; verify public default
   runtime acquisition before merging.
2. Check active [browser benchmarks](../benchmarks/browser/README.md) via
   `npm --prefix benchmarks/browser run examples:check`, track per-workload
   ports with an owner/check, and test exporters against the new pin.
3. Keep unqualified candidates local; publish catalog pins only for qualified
   commits verified in [candidate CI](../.github/workflows/example-candidate.yml).

## Backports

**No maintenance branch is active.** VIR supports at most one older Lean line,
chosen by the maintainer. Start all work on `main`; when a maintenance branch is
active, cherry-pick in a linked worktree (`git cherry-pick -x "$commit"`),
refresh Lean/Wasm/packages, generate the PR scaffold with
`scripts/pr-message.sh --base "$line" --backport-of "$pr"`, and follow
[landing rules](../CONTRIBUTING.md#landing-and-completion).

## Generated Artifacts

Keep generated artifacts out of Git **except** generated bindings written by
`npm run generate:lean-bindings` (`Vir/**/Generated*.lean` and
`web/src/host/generated/`, verified by `npm run check:lean-bindings`).

| Artifacts | Producer / notes |
| --- | --- |
| `web/public/vir-upstream.wasm`, `vir-upstream.dev.wasm`, demo `.irpkg` | `npm run build:demo` (`dev` Wasm profile by default; reused by runtime/no-build checks; `VIR_PACKAGE_JOBS=1` forces serial package generation in `generate:package` / `build:demo-package`). |
| Stripped release + unstripped debug Wasm | `npm run build:demo:release` (required by SDK/local archives and SDK smokes). |
| Content-named runtime pack (`build/artifacts/runtime/`) | `lake build vir_resource_pack && npm run package:runtime` (maintainer only; destination must not exist). |
| `web/dist/` (site, SDK/local archives, analysis pages) | `npm run build:site` (required before `test:pages:browser`). |
| Native Infoview server libraries | `lake build VirInfoviewAssets:shared` builds the asset RPC alone. `lake build VirInfoviewServer:shared` also builds the package compiler. Neither needs a runtime pack. |
| Infoview widgets (`VirInfoview`) | `lake build VirInfoview` builds the widget shell and the embedded runtime RPC without npm. `lake build Vir.Infoview.Widget` embeds only the `infoviewWidget` JS from the pack. `VirInfoviewCore` and `VirInfoviewBindings` need no pack. |
| Embedded runtime RPC (`VirInfoviewRuntime`) | `lake build VirInfoviewRuntime` embeds the content ID, descriptor JSON and Base64 Wasm without building the widget shell or full bundle carrier. |
| Local `.irpkg` packages | [PACKAGE_TOOLING.md](reference/PACKAGE_TOOLING.md#generate-a-local-package-prepareirpkg). |

Ignored diagnostic outputs live under `build/` (`upstream-probe/boundary.md`,
`upstream-probe/link.map`, `generated/*.report.md`, `fixtures/summary.json`,
`bindings/`, `type-descriptors/`, `vir-surface/`) and `.tools/`. Rebuild with
`npm run build:demo` whenever Wasm or demo package inputs change.

### Testing an unpublished Infoview widget

```bash
npm run build:demo
export VIR_RUNTIME_PACK="$PWD/build/upstream-probe/runtime.virres"
npm run test:infoview
```

Keep `VIR_RUNTIME_PACK` exported in the same shell for `test:tutorials`,
`check:package`, `build:demo-package`, and Infoview browser checks; unset it
before switching revisions.

`node tests/packages/infoview-bundle-downstream.mjs` builds
[the downstream widget](../tests/packages/InfoviewImports.lean) with npm
blocked and a synthetic pack. To check it in the editor, copy that file to
a fresh Lake library that depends on VIR, build it with the matching runtime
pack, and open the proof. The panel should display `Hello from Lean RPC`.
For published revisions, leave `VIR_RUNTIME_PACK` unset to test acquisition.

## Smallest Useful Check

Pick the narrowest check for your change ([package.json](../package.json) owns
exact definitions). Broad `npm test` includes `test:runtime`'s browser group
(`browser-navigation`, `abortable-effects`, `react-portal-prefix`,
`react-lean-ref`, `react-hydrate-root`), but resource
and Pages browser checks run separately.

- **Docs / mailbox / quiet runner / PR metadata:** `npm run check:docs`,
  `npm run test:mailbox`, `npm run test:quiet`, `npm run test:pr-message`,
  `npm run check:api-coverage`.
- **Handoffs:** record tested commit, checks, and remaining risks
  ([AGENTS.md](../AGENTS.md#agent-coordination)); recheck shared boundaries after
  combining branches.

### Quiet command capture

Capture noisy non-interactive output under ignored `build/logs/` while printing
one status line (or a short failure tail; default 40 lines):

```bash
npm run quiet -- -- lake build Vir
npm run quiet -- -- npm test
```

Pass `--log PATH` / `--tail N` before `--`. Preserves exit codes and signals
POSIX process groups on Ctrl-C/SIGTERM (do not use for interactive servers).
Tests: `npm run test:quiet`.

### Package and fixture work

| Area | Check command(s) | Prerequisites / scope |
| --- | --- | --- |
| Resource pack production & release tooling | `npm run test:resources:production` | npm + Lean notices (synthetic Wasm/fake `gh`). |
| Resource cache, tracing & `VIR_NATIVE_EXTERN_MANIFEST` rejection | `npm run test:resources:cache` | Lean + Node; pass real pack for execution checks. |
| Interface classifier & head reduction | `npm run test:interface` | Lean only (no Wasm/npm). |
| Package config / catalog / output planning | `npm run test:packages:unit`, `npm run check:package` | Export `VIR_RUNTIME_PACK` for `check:package`. |
| Module input & CLI regressions | `npm run test:runtime -- module-input` / `module-cli` | Demo artifacts + `test:packages:unit`. |
| Compiled import sharing & generator RSS | `npm run test:generator:imports`, `npm run test:generator:memory` | Memory check needs GNU `/usr/bin/time` + `VIR_RUNTIME_PACK` (8 GiB budget; supports `-- --no-build`). |
| Lake facets & cache-only restoration | `npm run test:lake`, `npm run test:lake:cache:wasm` | `:wasm` executes real package sets with `web/public/vir-upstream.wasm` (`--keep` retains temp dir). |
| Fixture oracle suite | `VIR_FIXTURE_FILTER=<sub> npm run test:fixtures` | Unit-only: `npm run test:fixtures:unit` (no Lean/Wasm). |
| IR builders, package ABI & codec tags | `npm run test:package-ir-builders`, `npm run check:package-abi`, `npm run check:ir-codec-tags`, `npm run test:runtime -- package-decoder` | Regenerate tags with `npm run generate:ir-codec-tags`. |

### Native and host boundaries

| Area | Check command(s) | Prerequisites / scope |
| --- | --- | --- |
| Constructor providers | `npm run test:constructor-providers` | After `npm run build:demo` (`WASI_SDK_PATH` if custom). |
| Wasm resource root allocator | `npm run test:resource-roots`, `npm run test:runtime -- resource-roots` | Allocation/growth failure injection + trap-clearing. |
| Native externs & client extern manifests | `npm run check:native-externs`, `npm run check:client-native-externs`, `npm run test:native:unit` | Lean + Node. |
| Boundary registry & boxed wrappers | `npm run generate:boundary-registry`, `npm run check:boundary-registry`, `npm run check:native-wrappers` | Add `test:upstream` for boxed wrapper changes ([scripts/native/README.md](../scripts/native/README.md)). |
| Interpreter & WASI behavior | `npm run test:upstream` (or `:no-build`) | Demo artifacts. |
| Lean bindings, JS providers & type fidelity | `npm run check:bindings` (fast start: `test:bindings:unit`, `test:bindings:lean`) | No Wasm/temp project for unit+Lean checks. |
| External `lean-zip` acceptance | `npm run accept:lean-zip -- /path/to/lean-zip` | For interpreter/ABI/lookup/conversion changes ([acceptance contract](../scripts/packages/lean-zip/README.md)). |

### Runtime, browser and analysis work

| Area | Check command(s) | Prerequisites / scope |
| --- | --- | --- |
| Resource loader, worker sharing & WebGL2 | `npm run test:resources:descriptor`, `npm run test:resources:browser` | Browser test needs release Wasm + Chromium (SwiftShader). |
| Authored Quickstart tutorial | `npm run test:quickstart:browser` | Export `VIR_RUNTIME_PACK` for unpublished revisions. |
| Runtime runner & smokes | `npm run test:runtime:unit`, `test:runtime:pure`, `test:runtime:lean`, `test:runtime -- --group browser` | `unit` needs no artifacts; `browser` runs `browser-navigation`, `abortable-effects`, `react-portal-prefix`, `react-lean-ref`, `react-hydrate-root` (needs Chromium + `VIR_RUNTIME_PACK`). |
| Infoview shell & snapshots | `npm run test:infoview`, `npm run test:tutorials` | Export `VIR_RUNTIME_PACK`; see [Infoview browser checks](#infoview-rpc-and-lifetime-checks). |
| React hooks, refs, `useId` & component identity | `npm run build:demo-package && CHROMIUM=/path/to/chromium node tests/browser/react-lifetimes.mjs` | Matching `vir-upstream.wasm` + `VIR_RUNTIME_PACK` (no site build). |
| Site & SDK/local archives | `npm run test:site`, [Browser Smoke](#browser-smoke) | Full `build:site` + Chromium. |
| Surface analysis & API coverage | `npm run test:surface`, `npm run test:surface:browser`, `npm run check:api-coverage` | [SURFACE_ANALYSIS.md](development/SURFACE_ANALYSIS.md). |
| Benchmarks, Wasm size & engine features | `npm run test:bench`, `npm run test:env-lookup:wasm-pair`, `npm run size:wasm`, `npm run test:wasm-extensions` | [PERFORMANCE.md](development/PERFORMANCE.md). |

## Filters, Concurrency and No-Build Checks

- **Fixtures:** `VIR_FIXTURE_FILTER=fib12 npm run test:fixtures:no-build` matches
  id, path, or entry name (skips only the demo/Wasm build; still builds Lean
  modules + `vir_irpkg`). See [EXAMPLES_AND_FIXTURES.md](development/EXAMPLES_AND_FIXTURES.md).
- **Runtime smokes:** `node tests/runtime/runner.mjs --list`,
  `npm run test:runtime -- package-decoder`, or `-- --group pure`.
  `VIR_RUNTIME_TEST_FILTER` filters by substring; `VIR_RUNTIME_JOBS` controls
  parallelism (`pure` runs in parallel; `lean` runs serially to avoid `.lake`
  contention).

## Browser Smoke

```bash
npm run build:site
CHROMIUM=/path/to/chromium npm run test:pages:browser
```

Serves `web/dist/` to headless Chromium over CDP (does not rebuild; set
`CHROMIUM` if not on `PATH` or default OS locations).

### Generation GC and mocked shell lifetime

Run against matching demo artifacts (no site build):

```bash
node --expose-gc tests/runtime/generation-gc-smoke.mjs
CHROMIUM=/path/to/chromium node tests/browser/generation-gc.mjs
CHROMIUM=/path/to/chromium npm run test:infoview:lifetime
```

`generation-gc*` checks callback/JSL finalizers and whole-generation collection
(diagnostic only, not a GC timing promise). `test:infoview:lifetime` checks
React 19.2 Suspense/Activity retirement, stale guards, and failure cleanup with
mocked transport. It compares render retries for thrown values such as
`null` against a direct React error boundary and checks that a new request
clears an expected retirement.

### Infoview RPC and lifetime checks

Export `VIR_RUNTIME_PACK` on unpublished revisions, then run:

```bash
CHROMIUM=/path/to/chromium npm run test:infoview:browser
```

Runs harness unit tests plus real `lake serve` Chromium checks:
- `tests/infoview/rpc-browser.mjs`: `RpcReferenceWidget` sessions, `WithRpcRef`,
  cancellation, and held stale replies.
- `tests/infoview/rpc-shell-lifetime.mjs` builds `VirInfoview` and checks
  generated panel modules, embedded runtime, project asset and package RPCs, UI unmount vs
  hard disposal, rapid-edit out-of-order replies, invalid-definition repair, and
  recovery on new RPC context.
- Focused units/smoke: `node --test tests/infoview/rpc-browser-harness.test.mjs`
  and `npm run test:runtime -- infoview-rpc-promise`.

### Upstream async-hook probe

```bash
CHROMIUM=/path/to/chromium node tests/infoview/upstream-async-probe.mjs
```

Manual Chromium characterization of published `@leanprover/infoview` hooks (npm
only; no Lean/Wasm). Findings live in
[INFOVIEW.md](guides/INFOVIEW.md#pinned-upstream-hook-limitations).

## CI Shape

Workflow definitions live in [`.github/workflows/`](../.github/workflows):
- `build-demo` builds release/debug Wasm, demo packages, `lean-vir-sdk`, and
  `lean-vir-runtime` for the PR head SHA; downstream browser, runtime, resource,
  and fixture jobs consume those artifacts in parallel.
- `contracts`, `lake-downstream` (cold, offline, restricted PATH verifying
  default targets leave runtime/infoview unbuilt), and `native-client` run
  independently.
- Lake and Wasm caches key independently (Wasm restores update timestamps on
  changed shim files by content hash; compiler/layout changes start clean).
- GitHub Pages runs `npm run build:site` (including surface/size explorers).

### Lean nightly checks

[nightly.yml](../.github/workflows/nightly.yml) runs daily (and on relevant PRs
or manual `leanprover/lean4-nightly:nightly-YYYY-MM-DD` dispatch) as an advisory
check with cold offline Lake + full Wasm/runtime/fixture jobs (14-day artifact
retention). The Wasm probe supports both Lean 4.37's `mpn.cpp`/`mpz.cpp` and
newer `Init.Data.Nat.BigRuntime` C providers (`lean4#16240`).

## Repository Protection

Protect `main` (and any active maintenance branch) in GitHub settings: require
PRs and enforce restrictions for administrators and agent accounts (review
bypass lists explicitly). Settings live in GitHub, not tracked files.

## Runtime Releases

Release tags match `lean-toolchain` (`node scripts/release-tag.mjs`) and require
explicit [maintainer approval](../CONTRIBUTING.md#landing-and-completion).
Pushing a `v*` tag triggers [release-sdk.yml](../.github/workflows/release-sdk.yml),
which verifies tag/toolchain/ABI agreement, runs `scripts/publish-sdk-release.sh`,
publishes the SDK archive and immutable `runtime-<VIR commit>.virres` (reusing
byte-identical assets, rejecting mismatches, rolling newly created/draft
releases back to draft on failure), and qualifies a fresh anonymous Git
consumer before marking a stable release Latest (RC tags remain prereleases).
See [SDK installation](reference/PACKAGE_TOOLING.md#install-the-browser-sdk-virsdk).
