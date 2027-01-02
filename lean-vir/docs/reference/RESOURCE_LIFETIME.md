# Optional resource contracts and lifecycle

Start with [application setup](../guides/APPLICATION_SETUP.md). This reference covers
independent `expectedExports` checks, in-memory byte preparation via the SDK,
pending-creation cancellation, and overlapping component loads. For the full
error-phase and status contract, see
[RESOURCE_BUNDLES.md](../reference/RESOURCE_BUNDLES.md#browser-lifecycle).

## What to reuse

| Available input | Prepare once | Work on each open |
| --- | --- | --- |
| Verified runtime selection, changing IR bytes | Use `prepareRuntime` to compile the Wasm module. | Snapshot and check the supplied packages. |
| Fixed runtime and program URLs | Use `prepareProgramAssets` to verify both resources and compile the module. | Reuse the private packages and module. |
| One opening from URLs | Call `createProgram` directly. | Verify the resources and check the requested exports before compiling. |

Every open checks its own `expectedExports` before creating a host. Each
successful call returns a fresh Lean instance with its own lifetime. Dispose
that program when its work ends. A failed or cancelled open leaves reusable
preparations available to other callers. A transferred asset port is single-use.

## Independent callable contracts

Require an independently reviewed callable contract at creation (keyed by full
Lean declaration name, e.g. from
[Client/Program.lean](../../fixtures/resources/client/program/Client/Program.lean)):

<!-- resource-contract-example -->
```js
const pending = new AbortController();
const stringInterface = {
  native: { type: { tag: "string" } },
  value: { tag: "string" },
};
const program = await createProgram({
  runtimeManifestUrl,
  programPackUrl,
  signal: pending.signal,
  expectedExports: {
    "Client.Program.greet": {
      args: [stringInterface],
      result: stringInterface,
      effect: "pure",
    },
  },
});
```
<!-- /resource-contract-example -->

Every other root export remains callable. Derive compound expectations from
separately reviewed compiler output (e.g. `toExpectedSignatureJson`), never
from the program being loaded. ABI agreement does not prove semantics.

## Owned programs from in-memory bytes

Hosts that already hold verified Wasm and `.irpkg` bytes can prepare a reusable
runtime via `prepareRuntime` from the matching SDK entry point. Pass the
resource runtime bundle's generated `bundle.json` as `runtimeManifest`, its
matching Wasm bytes as `wasmBytes`, and the independently selected
`expectedRuntimeContentId` (e.g. `resources.runtime.contentId` from your build,
never computed from the received envelope):

```js
import { prepareRuntime } from "./js/vir-runtime.js";

const pending = new AbortController();
const runtime = await prepareRuntime({
  wasmBytes,
  runtimeManifest,          // resource runtime bundle's generated bundle.json
  expectedRuntimeContentId, // independently selected contentId for that build
  signal: pending.signal,
});
const program = await runtime.createProgram({
  irPackageSet: [dependencyBytes, rootBytes], // root last; one member is also valid
  expectedExports,          // independently reviewed callable contracts
  signal: pending.signal,
});
try {
  const result = program.call("Client.Program.greet", "Ada");
} finally {
  program.dispose();
}
```

- **Option placement:** Pass `imports`, `hostBindings`, `defaultHostBindings`
  and `requireHostBindings` to **`prepareRuntime(...)`** (browser and Node entry
  points keep their usual host defaults when omitted). As with URL creation,
  preparation reads these options from own properties, including non-enumerable
  properties, before its first await. It keeps references to the supplied
  providers. Pass `defaultHostBindings: null` to disable the default provider.
  `runtime.createProgram(...)`
  accepts **only** `irPackageSet` and optional `expectedExports` / `signal` and
  rejects host-configuration options with `TypeError`.
- **Admission & isolation:** `prepareRuntime` copies bytes/envelope at entry,
  verifies canonical content ID, VIR compatibility, and Wasm SHA-256/length,
  and compiles the `WebAssembly.Module` without creating a live instance or
  fetching `runtimeModule`. It returns a frozen `{ createProgram, share }` creator
  reusable across independent programs. Raw `WebAssembly.Module`, URLs, or
  unverified identity strings cannot substitute for `wasmBytes` +
  `runtimeManifest` + `expectedRuntimeContentId`. The development Wasm is not
  interchangeable with a bundle's release Wasm.
- **Matching assets:** Keep compiler, SDK JS, Wasm, and packages from the same
  build; the envelope cannot attest to arbitrary executing JS.
- **Scope & cancellation:** Each `program` exposes only `call`, `callWith`,
  `status`, and idempotent `dispose` (disposing a program leaves `runtime`
  reusable). Neither `prepareRuntime` nor `runtime.createProgram` imposes an
  implicit deadline (URL loading keeps its 120 s deadline). Cancellation scopes
  are per-call: aborting after `prepareRuntime` does not invalidate `runtime`,
  and aborting after `createProgram` does not dispose `program`. Cancellation
  cannot preempt in-flight compilation or synchronous Lean execution (terminate
  the worker if needed).

### Share verified runtime preparation with workers

For multiple application-owned workers, prepare and verify the runtime once in
the owner, then post each worker a snapshot from `share()`:

```js
const prepared = await prepareRuntime({
  wasmBytes,
  runtimeManifest,
  expectedRuntimeContentId,
});

worker.postMessage({ preparedRuntime: prepared.share() });
```

In each worker, adopt the snapshot with the independently selected content ID and
worker-local host configuration:

```js
const prepared = await prepareRuntime({
  preparedRuntime: message.preparedRuntime,
  expectedRuntimeContentId,
  signal: workerStop.signal,
});
const program = await prepared.createProgram({ irPackageSet });
```

The snapshot contains the compiled `WebAssembly.Module`, a protocol marker,
compatibility metadata and runtime content ID, not Wasm bytes or live Lean
state. The receiver checks the marker, module type, compatibility and selected
content ID, then creates its own host factory. Workers share compilation, while
each program still gets an independent instance and state. If adoption fails,
the sender's prepared handle remains usable; call `share()` again to make a
fresh snapshot. Program package buffers can be posted separately. Terminate a
worker for a hard stop during synchronous Lean execution.

The marker and ID check detect mismatched inputs; they do not authenticate the
sender or prove that a manually constructed `WebAssembly.Module` matches the
claimed ID. As with the input byte API, only adopt snapshots received from the
trusted owner that prepared them.

## Pending-creation cancellation

`signal` cancels pending creation only. Cancellation rejects with `AbortError`;
always check `Object.hasOwn(error, "cleanupError")` even when suppressing
expected `AbortError`s (cleanup can throw `undefined` or `null`):

```js
try {
  const candidate = await createProgram(options);
  // Hand off to the host's existing generation/disposal guard.
  acceptCandidate(candidate);
} catch (error) {
  if (Object.hasOwn(error, "cleanupError")) reportCleanup(error.cleanupError);
  if (error.name !== "AbortError") throw error;
}
```

## Overlapping loads

Each mount **and** unmount must invalidate older pending work so stale
successes are disposed and stale rejections never overwrite the current view.
Keep this policy in the host component (`setStatus` must be synchronous and
non-throwing; event handlers read only `current`):

<!-- resource-mount-example -->
```js
let generation = 0;
let current = null;

function unmount() {
  const mine = ++generation;
  const previous = current;
  current = null;
  try {
    previous?.dispose();
  } finally {
    if (mine === generation) setStatus("Disposed");
  }
  return mine;
}

async function mount() {
  const mine = unmount();
  if (mine !== generation) return;
  setStatus("Loading");
  let candidate;
  try {
    candidate = await createProgram({ runtimeManifestUrl, programPackUrl });
  } catch (error) {
    if (mine === generation) setStatus("Failed");
    throw error;
  }
  if (mine !== generation) {
    candidate.dispose();
    return;
  }
  current = candidate;
  setStatus("Ready");
}
```
<!-- /resource-mount-example -->

Observe every `mount()` promise with a report-only rejection handler (e.g.
`mount().catch(reportError)`) so logging a stale failure cannot overwrite the
current status. Capturing the generation token before `previous?.dispose()`
keeps synchronous reentrant `mount()` or `unmount()` calls inside `dispose()`
from publishing a stale program or clobbering `"Loading"`. Unmount still
invalidates pending work even if `dispose()` throws; separate components keep
independent generations.
