# Supported inputs and review assumptions

VIR assumes cooperative users and developers following documented workflows.
Packages are trusted executable artifacts produced by the supported compiler and
tools; editing artifacts outside documented interfaces has undefined behavior.
VIR is neither a hostile-program admission service nor a Lean kernel proof
checker for generated IR.

Changing a shared cross-project contract requires explicit handoff and
agreement before either repository implements against it.

## Scope of shipped work

- Ship behavior approved by the maintainer or requested by a concrete user,
  along with supporting code, tests, and docs. Do not add options, aliases, or
  fallback frameworks for hypothetical consumers.
- Tracked documentation covers current contracts, workflows, limitations, and
  durable rationale. Keep agent handoffs, status matrices, transcripts, and
  dated test logs in CI, PRs, release metadata, or local coordination storage.

## Matching build revisions

JS runtime modules and Wasm binaries must come from the **same VIR revision and
build** ([matching runtime assets](../reference/JS_RUNTIME_API.md#matching-runtime-assets),
[HARNESS.md](../HARNESS.md#setup)). Mixing revisions is unsupported (even if
instantiation succeeds or ABI numbers match) and is not a product bug or reason
to add compatibility adapters.

## Supported runtime construction

- **Applications:** `createProgram` via [application setup](../guides/APPLICATION_SETUP.md).
- **In-memory byte hosts:** SDK `prepareRuntime` → `runtime.createProgram` via
  [in-memory admission](../reference/RESOURCE_LIFETIME.md#owned-programs-from-in-memory-bytes).
- **Lower-level hosts:** `createVirRuntime`, `createVirRuntimeFactory`, or
  `VirRuntimeFactory` (every instance has an attached `VirHostState`, even in
  Node or with null/empty bindings).
- Nested SDK modules, raw `runtime/core.js` construction without host state,
  and private resource IDs are internal/test surfaces, not public application
  APIs.

## What must work

Review both the happy path and ordinary operational failures:

- Config typos, missing prerequisites, and producer/consumer ABI mismatches
  must fail with clear diagnostics.
- Lake-returned artifacts are authoritative (including cached/relocated private
  implementation artifacts; an unchanged path ≠ unchanged implementation).
- Acquisition selects only the exact requested identity (never an older
  revision or implicit Wasm build), installs atomically without modifying Lake
  cache hardlinks, and rejects accidental byte corruption. Read-only inputs may
  follow symlinks; managed outputs reject symlink aliases.
- Published inventories materialize portably without collisions; metadata is
  derived from the producer's result.
- Async races, cancellation, disposal, and error reporting preserve ownership
  and never mask the original failure.
- Live editor snapshots keep their authoritative unsaved environment rather
  than silently reading stale disk artifacts.

## What checks mean

Validate at boundaries where facts can diverge (config, acquired/persisted
bytes, independent contracts, runtime ownership); inside a trusted pipeline,
derive metadata once and reuse typed results.

- A SHA-256 digest detects accidental corruption; it does not prove publisher
  authenticity, compiler provenance, callable types, or semantics.
- Independent `expectedExports` / `expectedRuntimeContentId` must come from a
  source independent of the artifact being loaded.
- Reserve **Lean soundness** for logical/kernel guarantees—keep artifact
  consistency, ABI agreement, ownership correctness, and execution admission
  distinct. A private constructor proves only what its constructor checks.
- Do not add production hardening solely for malicious JSON, hostile path
  races, forged manifests, or adversarial IR; keep justified operational/format
  bounds only.

## How to review and change behavior

1. Identify the documented public entry point, preconditions, and concrete wrong
   behavior; separate supported-path bugs from internal consistency or
   unsupported-use hardening.
2. Reproduce inferred defects with a small real producer/consumer case before
   changing code.
3. Keep entry points thin over canonical acquisition, analysis, and encoding.
4. Preserve interfaces and byte identities during internal refactoring; any
   digest, format, callable contract, or lifetime change requires explicit
   migration review (no legacy aliases).
5. Record exact source/runtime identities in coordination/CI/release records,
   distinguishing inspected code, local runs, and consumer reports.
6. Use Lake hashes for internal build traces and keep SHA-256 where published
   formats specify `sha256` (prefer upstream digest implementations when
   available).
