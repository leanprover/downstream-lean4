# Data boundaries

VIR has one compiler-owned descriptor kernel plus opaque handles, exposed
through distinct entry points according to **locality** (in-memory vs.
wire/storage vs. build-time) and **who drives the call** (JavaScript vs. Lean).

## Decision map

| Need | Locality | Mechanism | Transport & host constraints | Reference |
| --- | --- | --- | --- | --- |
| Pass DOM, Canvas, React, Promise, or AbortSignal values | In-memory | Nominal `@[vir_js_interface]` views (`Element`, `Js.String`, `Js.Promise`, `Js.Array α`, `Js.Any`) and `Js α` | Zero-copy handle table; host calls are **synchronous** (async APIs cross as `Js.Promise` + `Js.Function.ofLean` callbacks); instance-local. | [Vir library](LEAN_VIR_LIBRARY.md), [Host bindings](../reference/HOST_BINDINGS.md) |
| Keep Lean state in JS (e.g. React `useState`/props) without decoding | In-memory | `JSL α` (`LeanRef.toJSL` / `LeanRef.fromJSL`) and `RuntimeRef α` | Opaque carrier bound to one runtime instance; not serializable or clonable; dies on `dispose()`. `LeanRef.toJSL` allocates a fresh JS carrier per call. | [Opaque Lean state](OPAQUE_LEAN_STATE.md) |
| JS host calls `@[vir_export]` with idiomatic JS values | In-memory | `program.call` / `runtime.call` (`"native"` codec) | Same process; `BigInt` (`Nat`/`Int`/`UInt64`), `undefined` (`Unit`), `Uint8Array` (`ByteArray`), tagged `{ kind }` variants/options. | [JavaScript API](JS_API.md#calls-and-manifest) |
| JS host loads/persists JSON for a Lean type | Wire / storage | `JsonSafeWriter.generate` (`T → String`) + `callWith({ argumentRepresentation / resultRepresentation: "json-safe-v1" })` | Closed `Type 0` domain (no `Float`, native-server `USize`, handles, or callbacks; stdlib maps via `registerClosedLibraryAdapter`). Requires JS glue around `callWith`. | [JSON-safe codecs](../design/JSON_SAFE_VALUE_CODEC.md) |
| Lean widget/client decodes a parsed JSON-RPC or `fetch` reply | Wire / storage | `JsonSafeWriter.generateJson` (`T → Lean.Json`) on server + `JsonSafeDecoder.generate` / `Js.FromJsonSafe` / `Js.decode?` in client | Host already parsed JSON into `Js.Any` (avoids JSON-in-JSON string escaping and Wasm `Lean.Json.parse`). Wire mismatches yield `Except.error`; operational errors propagate through `RuntimeM`. | [Infoview replies](INFOVIEW.md#structured-typed-replies), [JSON-safe codecs](../design/JSON_SAFE_VALUE_CODEC.md#structured-leanjson-replies-and-lean-side-jsdecode) |
| Defer a field in a parsed reply until it is used | In-memory projection | `Js.Lazy α` and `Js.Lazy.decode?` | Retains the exact JS value. Generate the client's decoder for the shallow projection and the server's writer for the full type. | [Deferred client fields](../design/JSON_SAFE_VALUE_CODEC.md#deferred-client-fields) |
| Keep an opaque server Lean object alive across Infoview RPC | Wire (server-owned) | `Server.WithRpcRef` / `RpcPtr` kept as exact JS objects | Registered by `@leanprover/infoview`'s RPC client; copying tokens into a Lean record or JSON string breaks liveness. | [Infoview server references](INFOVIEW.md#server-references-and-response-types) |
| Read external / third-party JSON schemas | Wire / storage | `Js.Object.get` + narrowing (`Js.String.fromAny`) or ordinary `Lean.Json` (`FromJson`) | Use for non-VIR schemas (LSP objects, external APIs). | [Infoview sessions](INFOVIEW.md#server-references-and-response-types) |
| Ship static immutable code/data with a site | Build-time | `.irpkg` / `.virres` resource bundles | Compiled ahead of time; no runtime JSON parsing; cannot carry live server state. | [Application setup](EMBEDDED_RESOURCES.md) |

`runtime.call`, `runtime.callWith`, and `Js.decode?` share one classifier, one
`{ native, value }` manifest descriptor format, and one JS-to-Wasm
materialization kernel ([Native value interfaces](../design/NATIVE_VALUE_INTERFACES.md)).

## Sharing types across the LSP widget boundary

For Infoview widgets where a native Lean LSP server and a browser VIR widget
share Lean types over `RpcSession`, separate code into three layers:

1. **`Protocol.lean` (shared pure types):** Closed Lean types and any
   `registerClosedLibraryAdapter` rules. **Must not** import browser modules
   (`Vir.Js`, `Vir.Browser`, `Vir.React`, or `Vir`), because native server C
   compilation rejects `__vir_js:...` browser externs
   ([native-precompiled clients](NATIVE_CLIENTS.md)).
2. **`Server.lean` (native LSP server):** Imports `Protocol`,
   `public import Vir.Package.JsonSafeWriter`, and
   `meta import Vir.Compiler.Interface.JsonSafeWriter`; emits `T → Lean.Json`
   via `JsonSafeWriter.generateJson` directly from `@[server_rpc_method]`.
3. **`Client.lean` (browser VIR widget):** Imports `Protocol`, `Vir.Js`,
   `Vir.React`, `Vir.Infoview`, and
   `meta import Vir.Compiler.Interface.JsonSafeDecoder`; decodes `Js.Any`
   replies with `Js.decode?` inside `RpcSession.callWithOptions` continuations.

Keep the widget's three state kinds distinct: **server snapshots** cross as
`json-safe-v1`, **browser-local widget state** stays in `JSL` / `RuntimeRef`,
and **server-owned handles** (`RpcPtr`) stay as exact JS objects.

Use a `Lean.Json` field for an extension payload whose shape is defined by the
application. The writer emits that field as JSON and the client constructs the
Lean value from the parsed tree. Precision across JS follows the JSON number
mapping, while typed `Nat` and `Int` fields keep their canonical decimal strings.

### Current `json-safe-v1` symmetry

| Side | Encode (`T → wire`) | Decode (`wire → Except String T`) |
| --- | --- | --- |
| **JS shell** | `callWith({ resultRepresentation: "json-safe-v1" })` | `callWith({ argumentRepresentation: "json-safe-v1" })` |
| **Native Lean server** | `JsonSafeWriter.generateJson` / `generate` | *Planned* (`JsonSafeReader`) |
| **Browser VIR client** | *Planned* (`Js.ToJsonSafe` / `Js.encode`) | `Js.FromJsonSafe` / `Js.decode?` |

Small client-to-server requests currently pass ordinary `Js.Object` values to
`RpcSession.callWithOptions`. Symmetric `Js.encode`, server `JsonSafeReader`,
and Lean `deriving` handlers (inline `deriving` on pure `Protocol.lean` plus
standalone `deriving instance` in `Client.lean` to keep browser externs out of
native servers) are planned follow-ups.

## Common pitfalls

- **Double-escaping JSON over `RpcSession`:** Return `Lean.Json` from
  `JsonSafeWriter.generateJson`, not the `String` from `generate`.
- **Serializing `JSL α`:** `JSL` is runtime-local; use `json-safe-v1` across
  `dispose()`, storage, or networks.
- **Browser imports in shared/server modules:** Keep `Vir.Js.*` out of
  `Protocol.lean` and `Server.lean`.
- **Unstable `useMemo` keys:** `LeanRef.toJSL` allocates a fresh JS carrier
  every call; retain the existing JS handle or use `RuntimeRef` for stable
  identity.
