# Lean browser benchmark catalog

Standalone browser benchmark application with no runtime dependency on Verso,
Reveal, Lake, or the parent VIR source tree (movable as its own repository root;
root VIR `bench:browser:*` scripts are convenience wrappers only).

## Active examples

Each example lives under `examples/<id>/` with `example.json`, `tests.json`,
and `controller.mjs`. `artifact-builds.json` pins exact producer/workload Git
commits; differential parity is the compatibility gate across backends.

| Example | Semantic boundary | Components / backends |
| --- | --- | --- |
| `prettyM` | `Std.Format.prettyM` rendered text + styling events (`VersoSlides.Pretty.*ForVir`) | VIR, FIR native, FIR LLVM (5 browser backends) |
| `lean-zip` | `ByteArray × level → raw-DEFLATE ByteArray` (native Lean oracle + independent inflate) | Client workload, VIR, FIR native, FIR C/Emscripten, `CompressionStream`, `fflate` |
| `illuminate` | Player trace replay (`Illuminate.Animation.Vir.replayTraceTyped`) | Illuminate workload/JS oracle, typed VIR, FIR zero-import selection |

## Quick commands

Run from `benchmarks/browser/`:

```sh
npm install
npm run examples:check
npm run example -- prettyM default --plan
npm run example -- prettyM default --materialize --prepare
npm run example -- prettyM default --test-only
npm run example -- lean-zip default --materialize --prepare --serve
npm run dev:partial          # serves catalog, marking unstaged examples "Not staged"
npm run dev                  # strict: requires exact staged artifacts for all active examples
npm test                     # unit + browser regression (set CHROMIUM if needed)
```

Pass `--toolchain [fir=|vir=]PATH` (or ignored `toolchains.local.json`) to use
existing clean checkouts at the catalogued commits instead of `_sources/`.
For complete source-build, packing, verification, and CI candidate details, see
[docs/ARTIFACTS.md](docs/ARTIFACTS.md); for adding an example or controller, see
[docs/EXAMPLE_FORMAT.md](docs/EXAMPLE_FORMAT.md).

## Serving & GitHub Pages deployment

Open <http://127.0.0.1:18334>. Root `/` is a neutral catalog that loads no
workload until selected (or via `?example=prettyM&variant=default`,
`?example=lean-zip&variant=default`, `?example=illuminate&variant=default`).
`scripts/serve.mjs` sends COOP/COEP headers; static hosts (GitHub Pages) fall
back to scoped `coi-serviceworker.js` (reloading once) plus `_headers`/`.htaccess`.

Pages deploys candidates built and validated inside its own job (no committed
accepted locks or promotion phase):

```sh
npm run pages:plan
npm run build -- --deploy illuminate=default --deploy lean-zip=default \
  --deploy prettyM=default
```

Admission requires exact canonical build, artifact-set ID, `tests.json` digest,
and zero missing/extra/symlink files. Backend filters in the dashboard are
presentation-only; downloaded JSON keeps all backends.

## Reproducible `prettyM` reports & campaigns

`npm run report` and `npm run campaign` drive the `prettyM` differential/timing
collector (`scripts/collect-report.mjs` / `scripts/run-campaign.py`) in fresh
browser contexts, writing to ignored `_results/`.

Because `/` is a neutral catalog that loads no example on its own, pass the
`prettyM` example URL explicitly while the server is running:

```sh
npm run report -- --url http://127.0.0.1:18334/?example=prettyM&variant=default
npm run campaign -- --url http://127.0.0.1:18334/?example=prettyM&variant=default
```

These collectors are `prettyM`-specific (`runPrettyDifferentialCorpus`);
timings from loaded or CI machines are observations, not accepted performance
evidence.

## Shared infrastructure

- `slices/` — Node-first upstream-direct validation and benchmark slices (`bench-slice/v1`, see [slices/README.md](slices/README.md)).
- `scripts/package-root.mjs` — movable application-root resolution.
- `scripts/validation-utils.mjs`, `scripts/process-utils.mjs` — Node config validation & subprocess helpers.
- `scripts/browser-utils.mjs` — Chromium selection for collectors and tests.
- `test/harness.mjs` — benchmark server & browser test lifecycle.
- `src/presentation.js` — backend identity, report normalization, shared filter/chart/table (browser-bundled; must not import Node script utilities).
