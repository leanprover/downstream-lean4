# Managed runtime composition

The public browser and Node factories instantiate one flat `VirRuntime`
through `VirRuntimeFactory`. Applications can keep Lean values and functions
opaque through `JSL` or pass structured values through the same runtime.
Lifecycle, ownership, and value conversion stay separated by module without an
inheritance chain:

| Module | Responsibility |
| --- | --- |
| `factory.js`, `factory-core.js` | Wasm acquisition, one host state per instance, package-set helpers, and construction-failure cleanup |
| `core.js` | Single `VirRuntime` class: package admission, startup, calls, argument transfer, failed-generation quarantine, and retirement |
| `object-core.js` | Object transport and consuming calls, exact JavaScript resources, and the single retained-value ownership registry for JSL and converted callbacks |
| `primitive-values.js` | Unit, resources, booleans, numeric values, strings, and byte-array conversion |
| `object-values.js` | Arrays, lists, options, pairs, structures, inductives, JSON, and automatic Lean-function conversion to JavaScript callables |
| `expr-values.js` | `Lean.Expr`, `Level`, `Name`, and `Literal` marshalling |
| `object-boundary.js` | Boxed-boundary requirements used by package admission |
| `host-state.js` | Host-call transactions, shared retained-value tracking, and binding-provider cleanup |

`core.js` installs the non-enumerable methods from `object-core.js`,
`primitive-values.js`, `object-values.js`, and `expr-values.js` once onto
`VirRuntime.prototype`. The retained cell holds the sole calling descriptor;
the shared owner manages lifetime. Public browser and Node entries select
their respective default binding providers declaratively, with no mutable
codec registry or runtime feature flag.

Factories and owned programs validate a private snapshot of each package.
They keep the root manifest and its byte range for installation. Before any
initializer runs, `core.js` checks the installed format version and manifest
bytes against that snapshot and calls `vir_validate_package_contract` to
compare the manifest with the native call tables. Deferred loads from
caller-owned bytes parse the installed manifest separately. Prepared programs
can share frozen metadata across instances. Each instance owns its call cache
and host state.

Conversion consumes the installed, validated and deeply frozen manifest directly.
`interface-manifest.js` owns descriptor-shape validation; the converters do not
repeat it for each field, element or callback. Argument and result support share
one traversal, with automatic functions permitted only in the result direction.
Layout plans and constructor-name lookups are derived once per immutable owner;
layout fields come from that owner rather than a separate caller-supplied list.
Only metadata is cached: each conversion allocates fresh slots for its owned Lean
references. Changing an internal descriptor after admission is unsupported.

This distinction applies to metadata, not application values. Each call still
checks JavaScript value shapes and numeric bounds, returned constructor tags,
supported scalar layouts and retained-value liveness/instance ownership. Argument
conversion can execute application code, so callback liveness is checked again
before native transfer. Package admission keeps its independent native contract
check; it is not replaced by these conversion caches.

The compiled [ManagedCore fixture](../../fixtures/runtime/ManagedCore.lean)
exercises a thin Lean boundary:

```lean
buildHeld : Nat → RuntimeM (JSL (Array Nat))
advanceHeld : JSL (Array Nat) → Nat → RuntimeM (JSL (Array Nat))
summarizeHeld : JSL (Array Nat) → RuntimeM String
makeSummaryHeld : JSL (Array Nat) → RuntimeM (JSL (Unit → String))
invokeSummaryHeld : JSL (Unit → String) → RuntimeM String
```

JavaScript transports opaque carriers between these calls. Lean owns traversal
and function application; JavaScript only converts the small primitive inputs
and summary results. The existing JSL identity, liveness and instance checks
apply to state and function carriers alike.

An unsupported structural entry is rejected before argument lowering or native
execution. Package admission validates the complete binary contract and
metadata. Ordinary managed callbacks retain their invocation metadata and share
JSL's retained-value cell, finalizer, and terminal tracking rather than using a
second native ownership registry. `core.js` owns the consuming named call and
typed closure application (`callClosure` via `vir_closure_apply_objects`); the
shared host state owns retirement.

JavaScript reachability and terminal runtime disposal retain their current
meaning; see [Lean-backed value lifetimes](../reference/HOST_BINDINGS.md#lean-backed-javascript-values)
for provider-cleanup admission and healthy versus failed retirement.
Canceling a timeout does not release a separately reachable carrier or
interrupt a synchronous Lean call. The flat runtime does not add per-value
public disposal, cycle collection, or post-trap interpreter re-entry: after a
fatal Wasm trap, only the six retirement-safe Wasm exports (four resource-root
operations and two diagnostic trap-message reads) remain callable while native
deallocation (`vir_obj_dec`, `vir_free_bytes`, `vir_abort_ir_package_set`) is
skipped under quarantine.

`tests/runtime/entry-composition.test.mjs` checks that the Node entry import
graph omits browser and Infoview providers. `tests/runtime/runtime-composition.test.mjs`
checks the flat `VirRuntime` prototype and liveness/call guard ordering. SDK
payloads must include every extracted module needed by the existing entries.
`tests/runtime/managed-core-smoke.mjs` compiles a small Lean fixture and exercises
opaque `JSL` ownership, function captures, reentry, and terminal retirement
against both Wasm profiles.
