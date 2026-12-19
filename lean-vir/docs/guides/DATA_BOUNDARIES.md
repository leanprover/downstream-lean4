# Data boundaries

VIR has one compiler-owned descriptor kernel plus opaque handles, exposed
through distinct entry points according to **locality** (in-memory vs.
wire/storage vs. build-time) and **who drives the call** (JavaScript vs. Lean).

## Decision map

| Need | Locality | Mechanism | Transport & host constraints | Reference |
| --- | --- | --- | --- | --- |
| Pass DOM, Canvas, React, Promise, or AbortSignal values | In-memory | Nominal `@[vir_js_interface]` views (`Element`, `Js.String`, `Js.Promise`, `Js.Array α`, `Js.Any`) and `Js α` | Zero-copy handle table; host calls are **synchronous** (async APIs cross as `Js.Promise` + `Js.Function.ofLean` callbacks); instance-local. | [Vir library](LEAN_VIR_LIBRARY.md), [Host bindings](../reference/HOST_BINDINGS.md) |
| Keep Lean state in JS (e.g. React `useState`/props) without decoding | In-memory | `JSL α` (`LeanRef.toJSL` / `LeanRef.fromJSL`) and `RuntimeRef α` | Opaque carrier bound to one runtime instance; not serializable or clonable; dies on `dispose()`. `LeanRef.toJSL` allocates a fresh JS carrier per call. | [Opaque Lean state](OPAQUE_LEAN_STATE.md) |
| JS host calls `@[vir_export]` with idiomatic JS values | In-memory | `program.call` / `runtime.call` (`"native"` codec) | Same process; `BigInt` (`Nat`/`Int`/`UInt64`), `undefined` (`Unit`), `Uint8Array` (`ByteArray`), `Float64Array` (`FloatArray`), tagged `{ kind }` variants/options. | [JavaScript API](JS_API.md#calls-and-manifest) |
| JS host loads/persists JSON for a Lean type | Wire / storage | `JsonSafeWriter.generate` (`T → String`) + `callWith({ argumentRepresentation / resultRepresentation: "json-safe-v1" })` | Closed `Type 0` domain (no `Float`, native-server `USize`, handles, or callbacks; stdlib maps via `registerClosedLibraryAdapter`). Requires JS glue around `callWith`. | [JSON-safe codecs](../design/JSON_SAFE_VALUE_CODEC.md) |
| Lean widget/client decodes a parsed JSON-RPC or `fetch` reply | Wire / storage | `Vir.toJsonSafe` on the server and `Js.decode?` in the client, with derived instances | The host parses JSON into `Js.Any`. Wire mismatches yield `Except.error`. Operational errors propagate through `RuntimeM`. | [Infoview replies](INFOVIEW.md#structured-typed-replies), [JSON-safe codecs](../design/JSON_SAFE_VALUE_CODEC.md#structured-leanjson-replies-and-lean-side-jsdecode) |
| Defer a field in a parsed reply until it is used | In-memory projection | `Js.Lazy α` and `Js.Lazy.decode?` | Retains the exact JS value. Generate the client's decoder for the shallow projection and the server's writer for the full type. | [Deferred client fields](../design/JSON_SAFE_VALUE_CODEC.md#deferred-client-fields) |
| Keep an opaque server Lean object alive across Infoview RPC | Wire (server-owned) | `Server.WithRpcRef` / `RpcPtr` kept as exact JS objects | Registered by `@leanprover/infoview`'s RPC client; copying tokens into a Lean record or JSON string breaks liveness. | [Infoview server references](INFOVIEW.md#server-references-and-response-types) |
| Read external / third-party JSON schemas | Wire / storage | `Js.Object.get` + narrowing (`Js.String.fromAny`) or ordinary `Lean.Json` (`FromJson`) | Use for non-VIR schemas (LSP objects, external APIs). | [Infoview sessions](INFOVIEW.md#server-references-and-response-types) |
| Ship static immutable code/data with a site | Build-time | `.irpkg` / `.virres` resource bundles | Compiled ahead of time; no runtime JSON parsing; cannot carry live server state. | [Application setup](EMBEDDED_RESOURCES.md) |

`runtime.call`, `runtime.callWith`, and `Js.decode?` share one classifier, one
`{ native, value }` manifest descriptor format, and one JS-to-Wasm
materialization kernel ([Native value interfaces](../design/NATIVE_VALUE_INTERFACES.md)).

For worker output, a `Uint8Array` lifted from `ByteArray` and a
`Float64Array` lifted from `FloatArray` each own a fresh, standalone
`ArrayBuffer`. Transfer it with `postMessage({ view }, [view.buffer])`
without a separate application copy. The transfer detaches that view and
leaves the runtime and other results usable. [JavaScript API](JS_API.md#calls-and-manifest)

## Sharing types across the LSP widget boundary

For Infoview widgets where a native Lean LSP server and a browser VIR widget
share Lean types over `RpcSession`, separate code into three layers:

1. **`Protocol.lean` (shared pure types)** uses
   `public import Vir.Package.JsonSafe` and
   `meta import Vir.Compiler.Interface.JsonSafeDeriving`. Declare closed
   types with `deriving Vir.ToJsonSafe` and keep any closed
   library adapter rules here. Use only native-safe imports in this layer.
   [Native-precompiled clients](NATIVE_CLIENTS.md)
2. **`Server.lean` (native LSP server)** imports `Protocol`, returns
   `Vir.toJsonSafe value` directly from `@[server_rpc_method]`. For an
   imported monomorphic type without a writer instance, meta-import the
   handler and use `deriving instance Vir.ToJsonSafe for T`.
3. **`Client.lean` (browser VIR widget)** imports `Protocol` and `Vir.Js`.
   The `Vir.Js` import makes browser deriving available. Add
   `deriving instance Js.FromJsonSafe for T` and call `Js.decode?` on
   `Js.Any` replies inside the `RpcSession.callWithOptions` continuation.
   For a separate client projection with `Js.Lazy` fields, derive the
   browser instance inline.

Use non-mutual types in shared widget protocols. The generated writer and
browser decoder support recursion within a single inductive definition.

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
| **Native Lean server** | `Vir.toJsonSafe` or `JsonSafeWriter.generate` for JSON text | [`JsonSafeReader.generate`](../design/JSON_SAFE_VALUE_CODEC.md#read-published-json-in-native-lean) for parsed `Lean.Json` |
| **Browser VIR client** | *Planned* (`Js.ToJsonSafe` / `Js.encode`) | `Js.FromJsonSafe` / `Js.decode?` |

Small client-to-server requests currently pass ordinary `Js.Object` values to
`RpcSession.callWithOptions`.

The pure `Vir.Package.JsonSafe` import supplies writer instances for the standard
wire primitives and for `Array`, `List`, `Option`, `Prod`, and `Except`.
For example, deriving `Vir.ToJsonSafe` for `Item` also enables
`Vir.toJsonSafe #[item1, item2]` and `Vir.toJsonSafe (some item)`.
[Built-in codec details](../design/JSON_SAFE_VALUE_CODEC.md#structured-leanjson-replies-and-lean-side-jsdecode)

## Common pitfalls

- Use `Vir.toJsonSafe` to return a structured `Lean.Json` RPC result and
  avoid double-escaping the payload.
- **Serializing `JSL α`:** `JSL` is runtime-local; use `json-safe-v1` across
  `dispose()`, storage, or networks.
- **Browser imports in shared/server modules:** Keep `Vir.Js.*` out of
  `Protocol.lean` and `Server.lean`.
- **Unstable `useMemo` keys:** `LeanRef.toJSL` allocates a fresh JS carrier
  every call; retain the existing JS handle or use `RuntimeRef` for stable
  identity.
