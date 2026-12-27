# Data boundaries

VIR has one compiler-owned descriptor kernel plus opaque handles, exposed
through distinct entry points according to **locality** (in-memory vs.
wire/storage vs. build-time) and **who drives the call** (JavaScript vs. Lean).

## Decision map

| Need | Locality | Mechanism | Transport & host constraints | Reference |
| --- | --- | --- | --- | --- |
| Pass DOM, Canvas, React, Promise, or AbortSignal values | In-memory | Nominal `@[vir_js_interface]` views (`Element`, `Js.String`, `Js.Promise`, `Js.Array α`, `Js.Any`) and `Js α` | Zero-copy handle table; host calls are **synchronous** (async APIs cross as `Js.Promise` + `Js.Function.ofLean` callbacks); instance-local. | [Vir library](LEAN_VIR_LIBRARY.md), [Host bindings](../reference/HOST_BINDINGS.md) |
| Keep Lean state in JS (e.g. React `useState`/props) without decoding | In-memory | `JSL α` (`LeanRef.toJSL` / `LeanRef.fromJSL`) and `RuntimeRef α` | Opaque carrier bound to one runtime instance; not serializable or clonable; dies on `dispose()`. `LeanRef.toJSL` allocates a fresh JS carrier per call. | [Opaque Lean state](OPAQUE_LEAN_STATE.md) |
| JS host calls `@[vir_export]` with idiomatic JS values | In-memory | `program.call` / `runtime.call` (`"native"` codec) | Same process; `Number` (`UInt8/16/32`, `USize`, `Float`, `Float32`), `String`, `Boolean`, `BigInt` (`Nat`/`Int`/`UInt64`), `undefined` (`Unit`), `Uint8Array` (`ByteArray`), `Float64Array` (`FloatArray`), tagged `{ kind }` variants/options. | [JS values](../reference/JS_VALUES.md) |
| JS host loads/persists JSON for a Lean type *(experimental)* | Wire / storage | `Vir.Interface.JsonSafeWriter.generate` (`T → String`) + `callWith({ argumentRepresentation / resultRepresentation: "json-safe-v1" })` | Closed `Type 0` domain (no `Float`, native-server `USize`, handles, or callbacks; stdlib maps via `Vir.Interface.registerClosedLibraryAdapter`). Requires JS glue around `callWith`. | [JSON-safe codecs](JSON_SAFE_CODECS.md) |
| Lean widget/client decodes a parsed JSON-RPC or `fetch` reply *(experimental)* | Wire / storage | `Vir.toJsonSafe` on the server and `Js.decode?` in the client, with derived instances | Host parses JSON into `Js.Any`. Wire mismatches yield `Except.error`; operational errors propagate through `RuntimeM`. | [Infoview replies](INFOVIEW.md#structured-typed-replies), [JSON-safe codecs](JSON_SAFE_CODECS.md#structured-leanjson-replies-and-lean-side-jsdecode) |
| Defer a field in a parsed reply until used *(experimental)* | In-memory projection | `Js.Lazy α` and `Js.Lazy.decode?` | Retains the exact JS value. Generate the client decoder for the shallow projection and the server writer for the full type. | [Deferred client fields](JSON_SAFE_CODECS.md#deferred-client-fields) |
| Keep an opaque server Lean object alive across Infoview RPC *(experimental)* | Wire (server-owned) | `Server.WithRpcRef` / `RpcPtr` kept as exact JS objects | Registered by `@leanprover/infoview`'s RPC client; copying tokens into a Lean record or JSON string breaks liveness. | [Infoview server references](INFOVIEW.md#server-references-and-response-types) |
| Read external / third-party JSON schemas | Wire / storage | `Js.Object.get` + narrowing (`Js.String.fromAny`) or, for small data, `Lean.Json` (`FromJson`) | Use for non-VIR schemas (LSP objects, external APIs). [`Lean.Json` is slow in Wasm](#common-pitfalls). | [Infoview sessions](INFOVIEW.md#server-references-and-response-types) |
| Ship static immutable code/data with a site | Build-time | `.irpkg` / `.virres` resource bundles | Compiled ahead of time; no runtime JSON parsing; cannot carry live server state. | [Application setup](APPLICATION_SETUP.md) |

`runtime.call`, `runtime.callWith`, and `Js.decode?` share one classifier, one
`{ native, value }` manifest descriptor format, and one JS-to-Wasm
materialization kernel ([Native value interfaces](../reference/NATIVE_VALUE_INTERFACES.md)).

For worker output, a `Uint8Array` lifted from `ByteArray` and a `Float64Array`
lifted from `FloatArray` each own a fresh, standalone `ArrayBuffer`. Transfer it
with `postMessage({ view }, [view.buffer])` without copying; the transfer
detaches that view while leaving the runtime and other results usable
([JS values](../reference/JS_VALUES.md#binary-arrays-and-worker-transfer)).

## Sharing types across the LSP widget boundary

*Experimental.* For Infoview widgets where a native Lean LSP server and a browser VIR widget
share Lean types over `RpcSession`, separate code into three layers:

1. **`Protocol.lean` (shared pure types):** `public import Vir.Package.JsonSafe`
   and `meta import Vir.Compiler.Interface.JsonSafeDeriving`. Declare closed
   non-mutual types with `deriving Vir.ToJsonSafe` and any closed library
   adapter rules here. Keep this layer strictly native-safe
   ([Native-precompiled clients](NATIVE_CLIENTS.md)).
2. **`Server.lean` (native LSP server):** import `Protocol` and return
   `Vir.toJsonSafe value` from `@[server_rpc_method]` (for imported monomorphic
   types, use `deriving instance Vir.ToJsonSafe for T`).
3. **`Client.lean` (browser VIR widget):** import `Protocol` and `Vir.Js`, add
   `deriving instance Js.FromJsonSafe for T`, and decode `Js.Any` replies with
   `Js.decode?` inside `RpcSession.callWithOptions` (for a client projection
   with `Js.Lazy` fields, derive the browser instance inline).

Keep the three state kinds distinct: **server snapshots** cross as
`json-safe-v1`, **browser-local widget state** stays in `JSL` / `RuntimeRef`,
and **server-owned handles** (`RpcPtr`) stay as exact JS objects. For
application-defined extension payloads, use a `Lean.Json` field (numbers follow
JSON number precision, while typed `Nat`/`Int` fields keep canonical decimal
strings).

### Current `json-safe-v1` symmetry

| Side | Encode (`T → wire`) | Decode (`wire → Except String T`) |
| --- | --- | --- |
| **JS shell** | `callWith({ resultRepresentation: "json-safe-v1" })` | `callWith({ argumentRepresentation: "json-safe-v1" })` |
| **Native Lean server** | `Vir.toJsonSafe` or `Vir.Interface.JsonSafeWriter.generate` | [`Vir.Interface.JsonSafeReader.generate`](JSON_SAFE_CODECS.md#read-published-json-in-native-lean) |
| **Browser VIR client** | *Planned* (`Js.ToJsonSafe` / `Js.encode`) | `Js.FromJsonSafe` / `Js.decode?` |

Small client-to-server requests currently pass ordinary `Js.Object` values to
`RpcSession.callWithOptions`. `Vir.Package.JsonSafe` supplies built-in writer
instances for wire primitives and `Array`, `List`, `Option`, `Prod`, and
`Except` (so deriving `Vir.ToJsonSafe` for `Item` enables `Array Item`,
`Option Item`, etc.).

## Common pitfalls

- **Using `Lean.Json` for large application data in VIR's Wasm interpreter:**
  `Lean.Json` is designed for Lean's native LSP server and is much slower than
  browser-native `Js.JSON.parse` when interpreted in Wasm. Note that `Js.decode?`
  reads only the `json-safe-v1` format (where `Nat` is a decimal string and
  unknown fields fail). For ordinary third-party server JSON, parse with
  `Js.JSON.parse` and read the fields you need; VIR has no typed decoder for
  arbitrary external JSON schemas yet.
- **Double-escaping RPC replies:** Return `Vir.toJsonSafe` (`Lean.Json`) rather
  than a JSON-encoded `String`.
- **Serializing `JSL α`:** `JSL` is runtime-local; use `json-safe-v1` across
  `dispose()`, storage, or networks.
- **Browser imports in shared/server modules:** Keep `Vir.Js.*` out of
  `Protocol.lean` and `Server.lean`.
- **Unstable `useMemo` keys:** `LeanRef.toJSL` allocates a fresh JS carrier
  every call; retain the existing JS handle or use `RuntimeRef` for stable
  identity.
