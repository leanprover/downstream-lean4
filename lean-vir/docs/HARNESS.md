# Harness

This guide covers maintainer setup, generated artifacts, check selection and CI.
Start with the [workflow overview](../README.md) to use VIR, the
[developer guide](DEVELOPER_GUIDE.md) to change its implementation, or
[tests/README.md](../tests/README.md) to add a test.

## Setup

```bash
npm install
npm run setup
npm run doctor
```

`setup` runs `fetch:lean`, `install:wasi` and `build:demo`. The toolchain in
`lean-toolchain` determines the matching upstream checkout under
`third_party/lean4-src/`. `doctor` fails for missing required commands/artifacts
and warns when Chromium is unavailable for browser checks.

After updating VIR, refresh the build and deployed assets together.
Rerun setup, then `npm run build:site` for the site and SDK archives.
Client applications should reacquire the matching runtime and SDK through
their normal build. Mixed-revision JS and Wasm are unsupported even when
instantiation succeeds. Check [asset identity](guides/JS_API.md#matching-runtime-assets)
and stale browser caches before reporting a failure.

The Wasm build defaults to 4 MiB initial memory and a 1 MiB stack. Set
`VIR_WASM_INITIAL_MEMORY` and `VIR_WASM_STACK_SIZE` in bytes to change them.
The probe compiles stale Wasm objects using up to eight workers, bounded
by the CPUs available to Node and a budget of 256 MiB of available memory
per worker. It uses one worker if Node cannot report available memory or
the budget is below 256 MiB. Set `VIR_WASM_JOBS=1` for serial compilation
or choose a worker limit from 1 to 999. Changing this limit alone leaves
cached objects valid. The build always links in the original source order.

The size explorer additionally requires GNU `objdump`, `readelf` and `c++filt`
from binutils.

## Toolchain Upgrades

Compare the affected adapters with the new Lean source and refresh their
immutable links. Update `vir-resources/compatibility.json`, rebuild the
compiler-specific artifacts and qualify a runtime for the exact compiler
and VIR source revision. Preserve content identities. Run the affected
acquisition, importer, fixture and downstream checks below.

### Catalog Migration Roadmap

The initial toolchain PR can precede individual workload ports.

1. Qualify the interpreter, native and Wasm boundaries. Check that the
   default runtime resources are publicly obtainable before merge.
2. List active [browser workloads](../benchmarks/browser/README.md) with
   `npm --prefix benchmarks/browser run examples:check`. Give each
   remaining port an owner, next action and acceptance checks on the
   private board, source PR or tracking issue.
   Run each exporter with the new pin and check its package in a browser.
3. Keep unqualified candidates local and client changes in their owning
   repositories. Publish catalog pins only for available, qualified commits.
   Check active workloads in [candidate CI](../.github/workflows/example-candidate.yml).
   Keep compiler and source identities for historical comparison backends.

## Backports

**No maintenance branch is active.** VIR supports at most one older Lean
line. The maintainer selects the branch, Lean version and starting commit
or retires the line. Update this section when that decision changes.

Start features, fixes and toolchain upgrades on `main`. Work directly on a
maintenance branch only for a requested line-specific repair. When a line
is active, record the backport PR, reason to skip or pending decision in the
source PR. Give deferred items an owner and revisit trigger on the private
board or, for ordinary clones, in the source PR or tracking issue.

For a selected fix, set the four variables below in your shell first.
Include necessary tests, harness changes and prerequisites in dependency order.

```bash
# line = active maintenance branch, slug = short name for the fix
# commit = landed main SHA, pr = source PR number
git fetch origin
git worktree add -b "fix/backport-$slug" ".worktrees/backport-$slug" "origin/$line"
cd ".worktrees/backport-$slug"
git status --short --branch
cat lean-toolchain
git cherry-pick -x "$commit"
scripts/pr-message.sh --base "$line" --backport-of "$pr"
```

Refresh the line's Lean source, Wasm and packages before running affected
checks. Link both PRs and explain conflict adaptations or omitted prerequisites.
The helper only prints a scaffold. Follow the [landing rules](../CONTRIBUTING.md#landing-and-completion)
for publication, CI and approval.

## Generated Artifacts

Generated artifacts are ignored and should remain outside commits unless the
maintainer requests a tracked fixture or report change. Generated binding
sources are the exception: `npm run generate:lean-bindings` writes the
checked-in `Vir/**/Generated.lean` declarations and the
`web/src/host/generated/` provider modules, because Lake builds and the
unbundled `web/src` runtime both use them without a generation step.
`npm run check:lean-bindings` rejects a stale copy.

| Artifacts | Preparation / use |
| --- | --- |
| `web/public/vir-upstream.wasm`, `vir-upstream.dev.wasm` and browser `.irpkg` packages | `npm run build:demo`; runtime and no-build smoke checks reuse these files. |
| Release Wasm and its debug companion | `npm run build:demo:release` strips the release file; the debug companion remains optimized and unstripped. SDK/local archives and SDK import smokes need both. |
| Content-named runtime pack and provenance under `build/artifacts/runtime/` | Maintainers run `lake build vir_resource_pack` then `npm run package:runtime` with an already-qualified release Wasm and build identity. The destination must not exist; parent directories are created. This never builds Wasm or runs during application acquisition. |
| `web/dist/`, including SDK/local archives and analysis pages | `npm run build:site`; required before `test:pages:browser`. |
| Infoview widget in the runtime pack | `lake build VirInfoview` and imports of `Vir.Infoview` or `Vir.Infoview.Widget` embed the pack’s `infoviewWidget` member without invoking npm. `VirInfoviewCore` and `VirInfoviewBindings` build without a pack. |
| Local `.irpkg` and reports | Follow [config-based local package preparation](guides/PACKAGES.md#generate-a-local-package). |

`npm run generate:package` prepares compiled inputs once, then runs up to
three independent generators. The default allows one worker per available CPU
and per 2 GiB of available memory, with a minimum of one. Set
`VIR_PACKAGE_JOBS=1` for serial generation or supply another positive integer
to override the limit. The `packages` timing measures elapsed time across the
batch. Individual package times can overlap. Logs stay in catalog order and
`--copy-public` copies files only after all selected packages succeed.

Other ignored outputs include object caches and reports under `build/`, package
`.input.json` / `.report.md` files and `downloads/` under `web/public/`, the
fetched Lean checkout, and local SDK/engine installs under `.tools/`. The probe
generates its C++ codec tags and native registry under `build/generated/` before
compiling the shim; Lean codec constants remain ordinary source.

For failures, inspect `build/upstream-probe/boundary.md`, its `link.map` and
generated native wrappers, the relevant `build/generated/*.report.md`, or
`build/fixtures/summary.json`. [Fixture coverage](development/EXAMPLES_AND_FIXTURES.md) explains
the summary fields. Binding and surface reports live under `build/bindings/`,
`build/type-descriptors/` and `build/vir-surface/`.

If runtime, infoview or no-build checks report missing `web/public/` artifacts,
run `npm run build:demo`. Rebuild when the source of the reused Wasm or packages
changes; a no-build command does not refresh them.

### Testing an unpublished Infoview widget

From the repository root, build a matching local pack and select it for Lake
and the checks that import the widget. The demo build links Wasm, creates the
pack, then generates the browser packages that use it.

```bash
npm run build:demo
export VIR_RUNTIME_PACK="$PWD/build/upstream-probe/runtime.virres"
lake build VirInfoview
npm run test:infoview
```

Keep the override in the same shell for tutorial and browser checks.
`npm run check:package` and `npm run build:demo-package` also import the widget
through the native Infoview example. Rebuild after editing the widget and
unset `VIR_RUNTIME_PACK` before switching revisions.
See the [Infoview guide](guides/INFOVIEW.md) for downstream projects.

## Smallest Useful Check

Choose checks for each changed boundary. [package.json](../package.json)
owns the exact command order. The broad `npm test` suite includes the
Chromium navigation smoke. Run the separate resource and page checks for
changes that affect those paths.

- For workflow docs, check linked sections, script names and examples against
  the checkout. For mailbox or log capture changes, run `npm run test:mailbox`
  or `npm run test:quiet` respectively.
- For a handoff, record the tested commit, checks and remaining risks.
  The [coordination rules](../AGENTS.md#agent-coordination) cover parallel work.
  After combining changes, rerun the checks for shared boundaries on the
  combined tree.

### Quiet command capture

For noisy non-interactive commands, retain stdout/stderr under ignored
`build/logs/` while printing one success line or a short failure tail:

```bash
npm run quiet -- -- lake build Vir
npm run quiet -- -- npm test
```

Use `--log PATH` and `--tail N` before `--` to select a log or change the
default 40-line failure excerpt. Command exit codes are preserved. Log-open
failure prevents startup; log-write failure stops the command.
Default logs have unique names and are created exclusively; a collision cannot
overwrite another run. An explicit `--log PATH` intentionally replaces that file.

On POSIX, Ctrl-C/SIGTERM stops the command's process group, escalating after
one second; cancellation exits 130/143. Deliberately detached sessions are
outside this scope. Windows only signals the direct child and is not qualified
by the Linux process tests. Do not use the wrapper for interactive servers or
when live progress is needed. Focused checks: `npm run test:quiet`.

### Package and fixture work

- Runtime production/release tooling: `npm run test:resources:production` checks
  missing-parent packaging, existing-output preservation and immutable release
  upload/reuse/mismatch behavior. It requires npm and fetched Lean notices, but
  uses synthetic Wasm and a fake GitHub CLI, not a public release or interpreter
  qualification.
- Embedded resource acquisition/tracing: `npm run test:resources:cache` includes
  cold/warm rejection of empty, missing and valid ambient native-manifest settings,
  direct native producer rejection, output preservation and unset recovery. It
  also exercises cache-only artifacts, private implementation changes and stage
  repair. Its default synthetic runtime tests build integrity,
  not Wasm execution; supply an exact runtime pack for the real-pack campaign.
- Interface head reduction and its rejection boundaries: `npm run test:interface`
  checks the classifier and export attributes locally and through a compiled
  module import, without Wasm or npm dependencies.
- Configuration, browser package catalog or output planning:
  `npm run test:packages:unit`. [Select a matching pack](#testing-an-unpublished-infoview-widget)
  before adding `npm run check:package` and runtime/browser
  checks against refreshed packages for catalog/root-selection changes. Fixture
  module changes also need the host/Wasm oracle suite.
- Compiled-module input and source re-elaboration regressions:
  `npm run test:runtime -- module-input`. For npm module CLI/config behavior,
  use `npm run test:runtime -- module-cli` alongside package units.
- Compiled import sharing: `npm run test:generator:imports` compares cached
  contexts to Lean's independent imports, including private visibility and
  import-level upgrades. It repeats these checks with relocated resolved
  artifacts and conventional project lookup disabled, including region reuse
  and a fresh-context missing-root control. For the memory check,
  [select a matching runtime pack](#testing-an-unpublished-infoview-widget)
  because demo-host includes the ReactProofWidgetHello tutorial.
  On Linux with GNU `/usr/bin/time`,
  `npm run test:generator:memory` measures the full demo-host generator and
  enforces an 8 GiB peak-RSS budget, retaining logs/package/results under
  `build/generator-memory-*`. Its `-- --no-build` option reuses prepared inputs.
  This is a resource regression, not a statistical latency benchmark.
- Lake facets, marked-module selection, downstream input tracing, output
  ownership or SDK installation: `npm run test:lake`. For isolated cold,
  cache-only (conventional root/dependency artifacts absent), restoration and
  imported-body invalidation checks, use `npm run test:lake:cache`.
  Once matching `web/public/vir-upstream.wasm` is available,
  `npm run test:lake:cache:wasm` also executes every phase's real package set:
  42 before the private-body change, 43 afterward. CI runs this after downloading
  the demo artifacts; source-only Lake checks do not require Wasm.
  CI runs `test:lake:facets` separately and executes the cache campaign only once,
  with Wasm. Every phase checks descriptor hashes and byte lengths against files.
  Failed cache campaigns retain and print their temporary workspace (including
  captured process errors, logs, setup maps and artifacts); successful normal runs clean
  up unless `--keep` is passed. CI uploads failed campaign workspaces for seven
  days, including hidden Lake files. Missing Wasm fails before workspace creation.
- Fixture behavior: `VIR_FIXTURE_FILTER=<substring> npm run test:fixtures`;
  omit the filter for the whole oracle suite. Expectations, structured
  diagnostics and runner configuration alone use `npm run test:fixtures:unit`,
  without a Lean or Wasm build.
- IR object builders: `npm run test:package-ir-builders`. For package ABI
  changes, run `npm run check:package-abi`; name/declaration tag changes also
  need `npm run generate:ir-codec-tags`, `npm run check:ir-codec-tags` and
  upstream smoke. Decoder validation/failure cleanup uses
  `npm run test:runtime -- package-decoder`.

### Native and host boundaries

- Constructor providers: after `npm run build:demo`, run
  `npm run test:constructor-providers`. This links the same Wasm objects used
  by the probe and compares constructor metadata and reference counts with
  the pinned native Lean library. The Wasm runner checks lookup and Float
  argument ownership and rejects a foreign external class. Run
  `npm run test:native:unit` for the interpreter declaration checks. Set
  `WASI_SDK_PATH` for a non-default SDK.
- Resource root allocator: `npm run test:resource-roots` compiles the actual
  allocator with test-only allocation/growth failure injection and checks
  identity, rollback/retry, release, slot reuse and terminal clearing after a
  trap. The `resource-roots` pure runtime suite checks integration and collection
  of retired payloads while their runtime remains reachable.
- Native declarations: `npm run check:native-externs`. Add
  `npm run check:client-native-externs` for client manifest selection, wrapper
  imports or provider handoff. Pure registry tooling uses
  `npm run test:native:unit`.
- Registry changes: regenerate with `npm run generate:boundary-registry`, then
  run `npm run check:boundary-registry` and `npm run check:native-wrappers` in
  addition to the declaration check. Boxed wrapper changes also need upstream
  smoke. See [native tooling](../scripts/native/README.md) for inspection.
- Interpreter or WASI behavior: `npm run test:upstream` builds the demo first.
  Use `npm run test:upstream:no-build` only after refreshing its artifacts.
- Lean host declarations, explicit conversions, JS providers or binding policy:
  `npm run check:bindings`. Array/Object/Promise type relationships can start
  with `npm run test:bindings:unit` and `npm run test:bindings:lean`; both are
  included in that gate and need no Wasm or temporary downstream project.
- External-client behavior across interpreter, package, ABI, native lookup or
  conversion changes: `npm run accept:lean-zip -- /path/to/lean-zip`. See
  [its acceptance contract](../scripts/packages/lean-zip/README.md); ordinary
  documentation or mechanical layout changes do not require this check.

### Runtime, browser and analysis work

- For program loading and worker sharing, run `npm run test:resources:descriptor`
  and then `npm run test:resources:browser`. The latter requires matching
  release Wasm and Chromium with SwiftShader. The resource suite selects
  this software renderer explicitly to run WebGL2 pixel checks on CI hosts.
- Run `npm run test:quickstart:browser` to exercise the authored tutorial.
  For an unpublished candidate, set `VIR_RUNTIME_PACK` to the absolute path
  of the matching [runtime pack](#generated-artifacts) before the test.
- Runtime runner catalog, filtering or scheduling: `npm run test:runtime:unit`
  requires no generated artifacts. Runtime/host/manifest/callback behavior uses
  `npm run test:runtime:pure` with existing demo artifacts; package generation
  and SDK imports use `npm run test:runtime:lean`. Use
  `npm run test:runtime -- --group browser` for navigation, portals and abortable
  effects. Install Lean and Chromium, build both demo Wasm profiles and
  [select a matching runtime pack](#testing-an-unpublished-infoview-widget).
  To isolate Strict Mode, late settlement, rollback and fatal retirement, run
  `npm run test:runtime -- abortable-effects`.
- For shell loading, widget-entry signatures, asset RPC or live module snapshots,
  [select a matching pack](#testing-an-unpublished-infoview-widget) and run
  `npm run test:infoview`. For actual-server RPC and
  lifetime behavior, use the [browser recipes below](#infoview-rpc-and-lifetime-checks).
- Site bundle or SDK/local archive shape: `npm run test:site` builds and checks
  the site. DOM, React, timers, animation and page interactions additionally
  need [Browser Smoke](#browser-smoke).
- For React hooks, refs and component identity,
  [select a matching pack](#testing-an-unpublished-infoview-widget),
  run `npm run build:demo-package`, then
  `CHROMIUM=/path/to/chromium node tests/browser/react-lifetimes.mjs`.
  Requires matching `web/public/vir-upstream.wasm` and npm dependencies, not a
  site build. Includes actual Lean/Wasm `useId` calls, committed rerender
  stability and accessible label/input/description links across instances and
  roots, with and without Strict Mode. The Pages suite runs the same probes
  using its `web/dist` artifacts.
- Surface analysis: `npm run test:surface`; add
  `CHROMIUM=/path/to/chromium npm run test:surface:browser` for report navigation
  or responsive layout. [Surface analysis](development/SURFACE_ANALYSIS.md) owns capture,
  comparison and rendering commands. API-coverage documentation uses
  `npm run check:api-coverage`.
- Benchmark harness/cache/sampling changes: `npm run test:bench`. Declaration
  lookup/provider performance uses `npm run bench:env-lookup -- --json <new-output-path>`
  and a separate `--cpu-profile` attribution run; see [performance](development/PERFORMANCE.md).
  After a demo build, `npm run test:env-lookup:wasm-pair` is a correctness smoke,
  not timing evidence. `npm run size:wasm` inspects built Wasm/linker-map sizes.
- Host-engine feature availability such as externref or JSPI:
  `npm run test:wasm-extensions`. Tutorial changes use `npm run test:tutorials`.

## Filters, Concurrency and No-Build Checks

`VIR_FIXTURE_FILTER` matches fixture id, source path, entry name and additional
roots by case-insensitive substring:

```bash
VIR_FIXTURE_FILTER=fib12 npm run test:fixtures
VIR_FIXTURE_FILTER=fib12 npm run test:fixtures:no-build
```

The no-build fixture path still builds the selected Lean modules and
`vir_irpkg`, then compares compiled host-driver and Wasm results. It skips only
the demo/Wasm build. [Fixture coverage](development/EXAMPLES_AND_FIXTURES.md) documents worker
limits and oracle expectations.

Select runtime smokes by id/path substring or group:

```bash
node tests/runtime/runner.mjs --list
npm run test:runtime -- package-decoder
npm run test:runtime -- --group pure
```

`VIR_RUNTIME_TEST_FILTER` also selects smokes; `VIR_RUNTIME_JOBS` controls worker
count. The `pure` group reuses demo artifacts and runs in parallel. The `lean`
group generates packages or checks SDK imports and runs serially to avoid
concurrent writes to shared `.lake` outputs. `build:lean-lib` uses Lake's ordinary
library target, not a second hand-ordered compilation tree. Pure runtime
smokes are distinct from the artifact-free runner unit tests.

## Browser Smoke

```bash
npm run build:site
CHROMIUM=/path/to/chromium npm run test:pages:browser
```

The browser runner serves `web/dist/` to headless Chromium over the Chrome
DevTools Protocol. It performs no build: missing artifacts or incompatible
package/manifest versions fail before Chromium starts, with `build:site` as the
remedy. Chromium is discovered in common Linux/macOS locations and `PATH`;
set `CHROMIUM` when it is elsewhere.

### Generation GC and mocked shell lifetime

These checks use matching demo Wasm/packages and npm dependencies, without a
site build:

```bash
node --expose-gc tests/runtime/generation-gc-smoke.mjs
CHROMIUM=/path/to/chromium node tests/browser/generation-gc.mjs
```

They cover callback/JSL finalizers and whole-generation collection. The browser
check bundles current source with real Wasm and official React Strict Mode and
Suspense. Retention controls distinguish collection from explicit cleanup.
Controlled-GC budgets are diagnostic: collection does not establish cleanup of
application-owned shared services or a Wasm capacity plateau.

For normal shell unmount/refresh and failed-setup teardown with real React and
Lean continuation bodies, but mocked asset/package RPC:

```bash
CHROMIUM=/path/to/chromium npm run test:infoview:lifetime
```

The runner builds its fixture package and checks generation isolation, retained
application activity, stale guards, prop-driven acquisition without polling,
failure cleanup and controlled GC.
The React 19.2 suite exercises both Suspense and Activity. It checks that
a failed widget stays retired across reveal, even when a refresh has
already selected a reusable runtime or a new one.
A red/green control resolves a pending load after committed removal but before
passive cleanup. Unexpected console diagnostics and unhandled rejections fail
the checks. Transport is mocked; the actual-server checks remain separate.

### Infoview RPC and lifetime checks

For an unpublished revision, [select the local pack](#testing-an-unpublished-infoview-widget)
before running the browser checks.

```bash
CHROMIUM=/path/to/chromium npm run test:infoview:browser
```

The aggregate runs support/cleanup/error-formatting units, both real-server checks
and the shell lifetime harness sequentially, as in CI. Each browser harness builds its Lean fixtures and bundles current JS
against official React, the pinned RPC client and a real `lake serve` process.
They need npm dependencies and matching `web/public/vir-upstream.wasm`, but no
site build; use `npm run build:demo` for missing or changed Wasm.

- `node tests/infoview/rpc-browser.mjs` checks position-specific sessions,
  native Promise results, genuine `WithRpcRef`, rejection, cancellation and
  rerendering with the `tutorials.RpcReferenceWidget` package. Held real replies
  test stale success independently of aborting.
- `node tests/infoview/rpc-shell-lifetime.mjs` uses the actual shell,
  `ShellLifetime` and `RpcBrowserServer`. Wasm/packages arrive through real
  asset/package RPC. Delayed success and rejection after UI cleanup enter Lean
  stale guards. The hard-disposal cases start requests, unmount, dispose, then
  deliver success or rejection: no Lean body is entered, and a native JavaScript
  observer catches the bridge error. They prove safe invalidation, not quiet
  teardown of the tutorial's discarded Promise chain. Live-generation
  and reference-round-trip controls distinguish them. The injected context
  accessor supplies official sessions; runtime instrumentation observes
  generations and supplies test bindings. Package/source/artifact hashes are
  reported after awaited teardown. It also checks readable build errors, slow
  initial acquisition, abandoned-candidate teardown, actual source edits,
  out-of-order replies, invalid-definition removal and repair, and recovery from
  failed initial acquisition with a new RPC context. The rapid-edit test
  holds the older package reply until the newer widget appears. It checks
  that the runtime disposed afterward received the held bytes and that
  the displayed runtime remains live. Controlled GC is covered separately.
  Server restart is outside these checks.

The shared LSP/cancellation/response-gate/Chromium harness has focused units:
`node --test tests/infoview/rpc-browser-harness.test.mjs`. The separate
`npm run test:runtime -- infoview-rpc-promise` smoke checks exact Promise/function
identity and explicit Lean continuations through real Wasm.

### Upstream async-hook probe

```bash
CHROMIUM=/path/to/chromium node tests/infoview/upstream-async-probe.mjs
```

This manual characterization runs published infoview hooks unchanged with React
in Chromium; it needs npm dependencies, but no Lean or Wasm. It is separate from
the server gate. The [RPC guide](guides/INFOVIEW.md#pinned-upstream-hook-limitations)
records the pinned-version findings and their implications for hook adoption.

## CI Shape

The `build-demo` job builds the release and debug Wasm pair and browser
packages. It uploads `vir-demo-artifacts`, a commit-addressed `lean-vir-sdk`
archive, and a `lean-vir-runtime` artifact containing the content-named pack
and provenance. The browser job also takes the built site, the runtime build
identity, and Lean notices from the same producer. Browser, runtime, resource,
and fixture checks run in parallel after the upload, building any additional
Lean inputs locally.

Contract checks run independently of artifact production. The
`lake-downstream` job starts cold and runs the Lake build, test, and lint
entry points with networking disabled and a restricted PATH. It checks that
the default targets leave the resource runtime and infoview unbuilt. The
native-client and Lake downstream checks run cold.

The `build-demo` Lake and Wasm caches key their inputs separately. Lake can
reuse a cache across Lean edits when the toolchain, package configuration,
and source paths and modes match. Lake checks content traces during the
build. A source rename or deletion changes the layout key, so an old
compiled module cannot survive under a removed name.

The Wasm key covers both shipped profiles and the compilation inputs. The
release probe links once, strips the release output, and copies the
unstripped reactor for the debug output. A compatible restore records which
shim files changed by content hash and makes those files newer than the restored
objects. Unchanged shim files and matching Lean sources keep their objects
across fresh checkouts. Clang depfiles and compile stamps still check the
inputs, including regenerated headers. A restore with a different compiler,
source layout, or build recipe starts with empty Wasm cache paths.

For PRs, jobs check out the PR head SHA. GitHub artifact lookup and the SDK
manifest use that same commit, keeping source and downloaded artifacts aligned.
The [workflow files](../.github/workflows) own job definitions. Pages runs
`npm run build:site`; [surface analysis](development/SURFACE_ANALYSIS.md) explains its
deployed surface/size explorers.

### Lean nightly checks

The [Lean Nightly workflow](../.github/workflows/nightly.yml) runs daily at
12:37 UTC. It also runs on relevant PRs and accepts an exact
`leanprover/lean4-nightly:nightly-YYYY-MM-DD` override when dispatched manually.
Each run selects one published nightly for two independent jobs. The Lake job
runs cold and offline with the same build, test, and lint checks as
`lake-downstream` in pinned CI. The runtime job checks that the fetched Lean
C++ source matches the nightly compiler, builds Wasm and the run-local SDK and
runtime pack, and exercises them through the downstream client, browser smokes,
and full fixture suite. GitHub retains the selected toolchain, source revisions,
local overrides, and diagnostics for 14 days. The workflow is advisory
alongside CI for the repository's pinned toolchain. It creates CI artifacts only.

The Wasm probe takes the integer runtime from the matching Lean source tree.
Lean 4.37 uses the upstream `mpn.cpp` and `mpz.cpp` fallback without system GMP.
Sources with `Init.Data.Nat.BigRuntime` use the upstream generated C providers
introduced in [lean4#16240](https://github.com/leanprover/lean4/pull/16240).
The reactor initializes the Prelude values needed by those providers. The
Wasm catalog registers the decimal extern used by `Nat.reprFast` when Lean
provides it. Keep both source lists while the pinned toolchain uses the older
runtime.

## Repository Protection

To enforce the [PR landing workflow](../CONTRIBUTING.md#landing-and-completion)
on GitHub, protect `main` and any active maintenance branch: require pull requests
and apply the restrictions to administrators and the account used by agents.
Review bypass permissions explicitly rather than assuming the agent account is
covered. See
[GitHub's branch protection settings](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches).
These repository settings are configured separately from the tracked guidance;
adding this policy to a PR does not enable them. Settings changes require their
own explicit maintainer selection.

## Runtime Releases

Release tags match the pinned Lean version, including any RC suffix.
Run `node scripts/release-tag.mjs` to print the tag. Milestones and the
internal SDK manifest version are independent. Existing tags stay unchanged.
Obtain [maintainer approval](../CONTRIBUTING.md#landing-and-completion)
for the exact release or additional asset before publishing.

Version tags beginning with `v` trigger
[release-sdk.yml](../.github/workflows/release-sdk.yml),
which rejects tags that do not match `lean-toolchain`, checks ABI versions,
builds/imports the SDK, checks the ordinary application against that candidate,
and publishes the SDK plus `runtime-<VIR commit>.virres`. Runtime acquisition
selects this exact source-derived name and verifies the descriptor's source
identity; there is no runtime lock to update. A missing revision fails clearly.
After publication, a fresh Git dependency must acquire that exact runtime through
the public default path and its bytes must equal the qualified candidate. The
workflow runs `scripts/publish-sdk-release.sh`: a command failure or handled
interrupt returns a newly created or previously draft release to draft and
clears its latest status. Cleanup preserves the original exit status and runs
once in the main shell. Recovery is best effort if the runner is lost. An already
public release keeps its visibility on a failed retry; the failing check requires
maintainer action. A failed recovery reports the required manual repair. Tags and
assets are retained for diagnosis.
New and previously draft releases are published as non-latest for public checks.
Stable releases become Latest only after runtime and SDK qualification succeeds;
RC tags remain non-latest prereleases. Content-addressed `resource-…` releases
remain separate. Runtime pack publication uploads absent assets, verifies and
reuses byte-identical assets on reruns, and rejects different bytes without
replacing them. The SDK archive
retains its existing replacement/retry policy. Runtime assets are read back
before publishing the draft. The client gate receives the produced pack as an
assertion-only expectation and compares actual staged, embedded and emitted
bytes, then executes one acquired-runtime call and disposal. The historical
stale-runtime negative and current same-profile substitution controls protect
the independence of that expectation. Create the tag from the final merged commit
so its manifest identifies the revision clients use. Before the tag exists,
select `VIR_SDK_ARCHIVE` or the exact-commit artifact path; the zero-argument
`:virSdk` facet targets the tagged release. See
[SDK installation](guides/PACKAGES.md#install-the-browser-sdk).
