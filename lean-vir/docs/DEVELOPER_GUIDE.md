# Developer Guide

This is the implementation map for Lean VIR contributors. User setup lives in
[README.md](../README.md), check commands in [HARNESS.md](HARNESS.md), and the
JavaScript boundary contract in [HOST_BINDINGS.md](reference/HOST_BINDINGS.md).
The [support scope](SUPPORT.md) defines which APIs are official versus
experimental.

## Implementation map

| Area | Main files | Responsibility |
| --- | --- | --- |
| Lean library | `Vir/` | Runtime monads, JS phantom/view types, generated bindings (`Vir/**/*.bindings.json`), browser/React/Infoview APIs, and interface classification. |
| Package tools | `Vir/GeneratePackage/`, `tools/` | IR package construction, manifests, closure discovery, and reports. |
| Resource packs | `Vir/Resources/`, `web/src/resource-program.js`, `web/src/resources/` | Pack construction, verified acquisition, prepared assets, and program lifetime. |
| Interpreter shim | `wasm/upstream_shim/` | Upstream interpreter integration, package provider, object ABI, and Wasm-owned resource roots. |
| Managed runtime | `web/src/runtime/instance.js`, `factory.js`, `factory-core.js`, `core.js` | Instantiation, one-generation package loading, calls, quarantine, and disposal. |
| Object & primitive transport | `web/src/runtime/object-core.js`, `primitive-values.js`, `primitive-value-normalizers.js`, `object-boundary.js` | Consuming calls, opaque `Js`/`JSL`/callback ownership registry, and primitive conversion. |
| Value codecs & manifest | `web/src/runtime/native-value-codecs.js`, `value-interfaces.js`, `constructor-value-interface.js`, `constructor-scratch.js`, `object-values.js`, `expr-values.js`, `interface-manifest.js` | Descriptor validation (`value-interfaces.js`), native & `json-safe-v1` codec compilation (`native-value-codecs.js`), constructor layout planning, low-level helpers, and `Lean.Expr` marshalling. |
| Shared host state | `web/src/runtime/host-state.js`, `web/src/host-boundary.js` | Host-import dispatch, rollback transactions, retained-value tracking, and provider cleanup. |
| Active host lifecycle | `web/src/host/vir-active-host-bindings.js` | Shared lifecycle plus timer and frame teardown. |
| Browser & Infoview providers | `web/src/vir-host-bindings.js`, `web/src/host/generated/browser-forwards.js`, `web/src/host/vir-infoview-*-bindings.js` | Generated browser forwards, handwritten adapters, and repository-owned Infoview protocol. |
| React providers | `web/src/vir-react-host-bindings.js`, `web/src/react/` | Experimental browser React 19 host. |

## Managed runtime composition

A compiled Wasm module may serve many programs. Each program gets a fresh
instance, host state and Lean heap. The raw factory owns optional Wasm
fetching, compilation and retries. The resource loaders and Infoview already
have a module. All three use `instantiateRuntimeModule` in `instance.js` to
run the reactor initializer and release a fresh provider if setup fails.

- `admitOwnedPackageSet` validates a private snapshot and keeps the root
  manifest with its exact bytes. Copy caller-owned input before awaiting.
  Verified pack members and freshly decoded Infoview RPC bytes are already
  private. Resource loaders also check that the compiler revision matches
  the selected runtime before instantiation. A deferred public load reads
  the installed manifest afresh.
- The raw factory and built-in widget use `installInitialPackageSet` to
  dispose a fresh instance if installation fails. The widget reuses a healthy
  service only when the compiled module and full package digest still match.
- On the resource paths, `openOwnedProgram` owns the instance through
  installation and the final cancellation check. The program takes ownership
  on success and uses the installed runtime's export index. Its `dispose`
  method detaches the runtime before cleanup, so reentrant disposal is safe.
- Before Lean initializers run, installation can abort an open package
  transaction. Once initialization begins, Lean may have published values.
  Failure at that point retires the instance. Use a fresh instance to retry.

These paths instantiate one flat `VirRuntime`. `core.js` installs methods
from `object-core.js`, `primitive-values.js`, `object-values.js`, and
`expr-values.js` once onto `VirRuntime.prototype`. Browser and Node entries
select their default binding providers. The composition tests in
`tests/runtime/entry-composition.test.mjs` check that Node excludes browser
providers and owned loaders exclude the raw factory.

- **Admission and caching.** Before running initializers, the runtime verifies
  the format version and manifest bytes, then calls `vir_validate_package_contract`.
  Codecs consume the deeply frozen manifest directly. Layout plans and constructor lookups are
  cached per immutable manifest owner. Each conversion still allocates fresh
  Lean object slots and checks value shapes, bounds, tags and handle liveness.
- **Unified retained-value registry:** `JSL` objects and converted Lean
  callbacks share one ownership cell, finalizer, and retirement table in
  `object-core.js` / `host-state.js`; `core.js` owns consuming named calls and
  typed closure application (`vir_closure_apply_objects`).
- **Post-trap quarantine:** After a fatal Wasm trap, native cleanup
  (`vir_obj_dec`, `vir_free_bytes`, `vir_abort_ir_package_set`) is skipped;
  only the six retirement-safe exports (`vir_resource_roots_{clear,active,capacity,reusable}`
  and `vir_last_trap_message{_size}`) remain callable. See
  [OBJECT_ABI.md](reference/OBJECT_ABI.md#post-trap-resource-root-invariants).

## Top-level call flows

**JavaScript → Lean (`call` / `callWith`):**
1. Resolve the export descriptor from the loaded package set.
2. Lower JS inputs into owned Lean objects via the compiled value codec.
3. Execute the declaration in the upstream IR interpreter.
4. Lift the Lean result back to JS and release temporary Lean objects (skipped
   after a fatal Wasm trap).

**Lean → JavaScript host import (`@[vir_js]`):**
1. The shim passes object pointers to `env.vir_js_call_objects`.
2. `host-state.js` lifts arguments according to the descriptor and opens a
   host-call transaction.
3. The JS binding receives exact JS values and runs **synchronously** (may
   return an unawaited `Promise` only when the declared result is an exact `Js`
   resource).
4. Lowering the result commits the transaction; failure rolls back newly
   created active resources.

## Ownership & React boundary

Three lifetime mechanisms govern the boundary: `externref` roots for JS values
held by Lean, private `JSL`/callback retention cells for Lean values held by JS,
and `HostLifecycle` for active timers/frames/React roots. See
[HOST_BINDINGS.md](reference/HOST_BINDINGS.md#lean-backed-javascript-values)
(including UI cleanup versus runtime disposal) and
[REACT.md](guides/REACT.md) for the experimental React 19 boundary (tested in
Chromium; Node provides no DOM/React).

## Adding a host import

1. Prefer declarative bindings in the owning `Vir/**/*.bindings.json` config
   and run `npm run generate:lean-bindings` (which emits `Vir/**/Generated*.lean`
   and `web/src/host/generated/browser-forwards.js`; verify with
   `npm run check:bindings`). See
   [BINDING_MODALITIES.md](development/BINDING_MODALITIES.md) and
   [BINDING_TOOLING.md](development/BINDING_TOOLING.md).
2. For handwritten adapters or custom bindings: choose the narrowest effect and
   explicit direct views / `Js.Nullable` / `Js.UndefinedOr` boundary (use
   `@[vir_js_explicit_conversion]` only for named conversions), wire active
   registrations to `HostLifecycle` and rollback, and keep conversion explicit
   at call sites (do not add parallel call-and-convert wrappers).
3. Add package-generation and runtime tests (Chromium for DOM/React semantics).

See [HARNESS.md](HARNESS.md#smallest-useful-check) for validation commands and
[CONTRIBUTING.md](../CONTRIBUTING.md) for PR rules.
