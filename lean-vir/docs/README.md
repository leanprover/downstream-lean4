# Documentation

VIR's primary goal is Lean-first browser apps and widgets (see
[Support scope](SUPPORT.md)). Start with the
[runnable Quickstart](../examples/tutorials/quickstart/README.md) and
[Application setup](guides/APPLICATION_SETUP.md) for the Lake packaging
workflow, the [experimental UI guides](#experimental-guides) for DOM/React/Infoview
authoring in Lean, or the [Developer guide](DEVELOPER_GUIDE.md) to work on VIR
itself.

## Start and core guides (supported)

- [Quickstart](../examples/tutorials/quickstart/README.md): complete standalone
  greeting project (`lake exe publish _site`).
- [Application setup](guides/APPLICATION_SETUP.md): Lake dependency pinning,
  `@[vir_export]` / `@[vir_startup]` / `vir_extern_fallback`, publishing
  `forSite`, and browser initialization.
- [Data boundaries](guides/DATA_BOUNDARIES.md): choose between in-memory handles
  (`Js.*`, `JSL`), native calls (`call`), and JSON-safe wire codecs (`callWith`,
  `Js.decode?`).
- [Lean library (core)](guides/LEAN_VIR_LIBRARY.md): supported `Vir.Js` /
  `Vir.Runtime` value representations, conversions, Promises, and custom
  `@[vir_js]` host imports.
- [Opaque Lean state](guides/OPAQUE_LEAN_STATE.md): pass Lean values across JS
  and React through `JSL α` handles without serializing.
- [JavaScript exceptions](guides/JS_EXCEPTIONS.md): catching synchronous host
  exceptions in `RuntimeM`, exact rethrow, and fatal runtime faults.
- [Support scope](SUPPORT.md): official runtime and interop boundary versus
  experimental conveniences.

## Experimental guides

- [Browser, DOM, Canvas, and WebGL2](guides/BROWSER.md): DOM receivers, checked
  casts (`x.as? View`), events, navigation, SVG, Canvas 2D, and WebGL2.
- [Web Workers](guides/WORKERS.md): Lean-created browser workers, typed
  messages, transferable native buffers, hard stop, and restart ownership.
- [React and JSX](guides/REACT.md): native values, components, hooks, JSX
  builders, and cancellation/callback-guard patterns.
- [Infoview widgets and RPC](guides/INFOVIEW.md): live editor widgets, sessions,
  `Server.WithRpcRef`, and ProofWidgets compatibility. Try the
  [RPC tutorial](../examples/tutorials/RpcReferenceWidget.md) and the
  [Native Infoview example](../examples/VirNativeInfoview/README.md).
- [JSON-safe codecs](guides/JSON_SAFE_CODECS.md): experimental `json-safe-v1`
  writers, native Lean readers, `Js.decode?` decoders, and closed library
  adapters.
- [Native-precompiled clients](guides/NATIVE_CLIENTS.md): using VIR's compiler
  and interface tools in native-precompiled Lean projects.

## Reference: JS runtime, packaging, and binary contracts

- [JavaScript runtime API](reference/JS_RUNTIME_API.md) and
  [JS ↔ Lean value conversion](reference/JS_VALUES.md): lower-level JS/TS SDK
  loaders for custom browser/Node.js hosts and minimal interop glue, value
  shapes, generations, WASI imports, and error lifecycle.
- [Resource bundles](reference/RESOURCE_BUNDLES.md) and
  [resource lifecycle](reference/RESOURCE_LIFETIME.md): pack values,
  compatibility, embedding, acquisition, cancellation, and overlapping loads.
- [Build architecture](reference/BUILD_ARCHITECTURE.md) and
  [package tooling](reference/PACKAGE_TOOLING.md): Lake facets, runtime
  distribution, loose `.irpkg` outputs, and `:virSdk` installation.
- [Host bindings](reference/HOST_BINDINGS.md): JS identity, foreign-value
  lifetime, rollback, UI cleanup, and runtime disposal.
- [Native value interfaces](reference/NATIVE_VALUE_INTERFACES.md): boundary
  descriptor design, tagged `Option` rationale, and
  [TypeScript grammar](../web/src/native-value-interfaces.d.ts).
- [Package generator](reference/GENERATE_PACKAGE.md): module inputs, closure
  selection, version matrix, and `.irpkg` emission.
- [IR package format](reference/IRPKG_FORMAT.md): binary sections, embedded
  manifest, and interface descriptors.
- [Object ABI](reference/OBJECT_ABI.md): Lean object construction, pointer
  ownership, and post-trap resource root invariants.
- [Upstream boundary](reference/UPSTREAM_BOUNDARY.md): interpreter and
  package-provider contract.
- [Client-native externs](reference/CLIENT_NATIVE_EXTERNS.md): C/C++ provider
  integration.

## Development: contribute, bind, and validate

- [Developer guide](DEVELOPER_GUIDE.md): implementation map, managed runtime
  composition, and top-level call flows.
- [CONTRIBUTING.md](../CONTRIBUTING.md): branch, PR, API-change, and
  documentation rules.
- [Harness](HARNESS.md): local setup, smallest useful checks, and CI workflows.
- [Review assumptions](development/REVIEW_ASSUMPTIONS.md): supported-input
  assumptions and validation boundaries.
- [Examples and fixtures](development/EXAMPLES_AND_FIXTURES.md): example layout
  and oracle rules.
- [Binding modalities](development/BINDING_MODALITIES.md) and
  [binding tooling](development/BINDING_TOOLING.md): TypeScript-to-Lean
  binding translation rules, shipped-bindings explorer, and type-anchor
  fixtures.
- [Performance](development/PERFORMANCE.md) and
  [browser benchmarks](../benchmarks/browser/README.md): measurement workflows.
- [Surface analysis](development/SURFACE_ANALYSIS.md): static dependency
  reports; [API inventory](API_COVERAGE.md): tracked coverage.
- [Mailbox protocol](development/MAILBOX_PROTOCOL.md): agent coordination.
