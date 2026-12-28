# Repository packaging tools

Applications do not use this directory; follow
[application setup](../../docs/guides/APPLICATION_SETUP.md). These scripts
serve hosted demos, tests, benchmarks, and runtime distribution.

| Files | Purpose / callers |
| --- | --- |
| `irpkg-generator.mjs` | Shared Lake acquisition adapter (`lake run virPrepare`) for repository producers and tests. |
| `prepare-irpkg.mjs`, `module-package-config.mjs` | Config-list `.irpkg` preparation for `/dev.html` and pages. |
| `generate-browser-package.mjs`, `browser-package-{config,plan}.mjs` | Demo/fixture catalog generation and memory test. |
| `check-demo-package.sh` | Demo-output checks. |
| `inspect-irpkg.mjs`, `irpkg-format.mjs`, `package-versions.mjs`, `check-package-abi.mjs` | Package inspection and ABI consistency checks. |
| `package-{sdk,local}-artifact.mjs`, `sdk-payloads.mjs`, `artifact-bundle.mjs`, `lean-notices.mjs` | SDK/local archives, legal notices, and `build:site` downloads. |
| `lean-zip/`, `illuminate/`, `vir-client-package-lib.mjs` | Pinned external benchmark/acceptance producers (`lean-zip/` [README](lean-zip/README.md); `illuminate/` exporter + `tests/packages/illuminate-source-project.test.mjs`). |

Do not wrap these scripts as an application workflow or duplicate Lake
acquisition in JS. Migrate callers with byte/behavior tests before removing a
retained tool.
