# Support scope

VIR's primary goal is a **Lean-first application experience**—Lean-only
application code where the only hand-written JavaScript is the bootstrap,
authoring browser apps, widgets, and DOM/React/Infoview UIs in Lean and
building them with Lake. Calling VIR from JS/TS hosts remains in scope for
minimal interop, bootstrap glue, and custom hosts, though it is not the primary
surface VIR expands: prefer simplicity and Lean-side ergonomics over growing
JS/TS-SDK boundary ergonomics.

Today, VIR's **officially supported** scope is the underlying application
runtime, Lake packaging workflow, and minimal JS/Lean interop:

- The Wasm interpreter and VIR runtime extensions.
- Lean object construction, layout inspection, retain/release, and call
  ownership through the low-level [object API](reference/OBJECT_ABI.md).
- Generation and loading of `.irpkg` programs and package sets.
- Explicit host bindings, exact JavaScript values (`Js.*`), opaque Lean-backed
  values (`JSL`), Lean callbacks, and calling exported Lean entry points from
  JavaScript.
- Automatic conversion of arrays whose elements use supported representations
  (such as `Array Nat`); arrays inherit the support status of their elements.
- Downstream Lake setup and automatic acquisition of an exact compatible
  prebuilt runtime without building Wasm in the application.

Supported means documented, maintained, and tested for the stated workflow and
pinned Lean/VIR versions. It does not promise arbitrary Lean programs, every
host environment, or compatibility across revisions. Runtime selection follows
the owning [VIR source revision](reference/BUILD_ARCHITECTURE.md#runtime-acquisition-is-a-separate-branch).

VIR maintains only the current contracts, with no legacy APIs or backward
compatibility layers. Applications must refresh their build setup and deploy
[matching JavaScript/Wasm assets](reference/JS_RUNTIME_API.md#matching-runtime-assets)
together. Contributors follow the [API change policy](../CONTRIBUTING.md#api-changes).

Start with [application setup](guides/APPLICATION_SETUP.md) (whose
`createProgram` facade exposes `status`, `call`, `callWith`, and `dispose`) and
[data boundaries](guides/DATA_BOUNDARIES.md) for the Lake packaging and minimal
interop workflow, plus the [experimental guides](README.md#experimental-guides)
for authoring browser, React, and Infoview UIs in Lean. Use the lower-level
[JavaScript runtime API](reference/JS_RUNTIME_API.md) only for Node.js, custom
JS/TS hosts, custom host bindings, or direct runtime access.

## Experimental conveniences

DOM, canvas, React, JSX, ProofWidgets, Infoview, editor/RPC integration, UI
lifecycle adapters, broad generated browser bindings, and automatic structural
conversion of records and custom inductives are experimental. Their guides and
tests remain useful for trying them, but being shipped, tested, or re-exported
by `import Vir` and default browser providers does not make an API officially
supported.

Build tools, pack encoding, and cache handling can implement supported workflows
without becoming public APIs; a module's directory or namespace does not
determine its support status.

## Experimental JSON-safe codecs

`deriving Vir.ToJsonSafe` / `Vir.toJsonSafe`, generated writers
(`Vir.Interface.JsonSafeWriter.generate` and `generateJson`), native Lean
readers (`Vir.Interface.JsonSafeReader.generate`), Lean-side `Js.decode?`
decoders (`Vir.Interface.JsonSafeDecoder.generate` / `Js.FromJsonSafe`), and
`callWith({ argumentRepresentation: "json-safe-v1" }, name, ...args)` (or
`resultRepresentation`) are implemented and experimental. See
[the JSON-safe contract](guides/JSON_SAFE_CODECS.md) for
supported domains, adapter rules, and limitations, and
[data boundaries](guides/DATA_BOUNDARIES.md) for when to choose `json-safe-v1`
over handles or native calls. Use matching runtime/SDK assets that include this
implementation.
