# Vir Library (Core Interop)

This guide covers VIR's **supported** core Lean library (`Vir.Js`, `Vir.Runtime`,
`Vir.Attributes`, `Vir.Resources.Assets`). Experimental browser, React,
Infoview, and JSON-safe surfaces have their own guides ([Browser](BROWSER.md),
[React](REACT.md), [Infoview](INFOVIEW.md), [JSON-safe codecs](JSON_SAFE_CODECS.md));
importing the `Vir` umbrella does not make experimental APIs officially
supported ([SUPPORT.md](../SUPPORT.md)).

## Choose a boundary representation

See [Data boundaries](DATA_BOUNDARIES.md) for the full decision map. Keep the
three value kinds distinct:

- `String` — ordinary Lean string (copied across the boundary on conversion).
- `Js.String` — exact JavaScript string handle (`String.toJs` / `JsValue.toString`).
- `JSL String` — opaque runtime-local JS carrier holding a Lean string
  (`LeanRef.toJSL` / `LeanRef.fromJSL`; see [Opaque Lean state](OPAQUE_LEAN_STATE.md)).

For JSON wire transport or Lean-side RPC decoding (`Js.decode?`), see
[JSON-safe codecs](JSON_SAFE_CODECS.md).

## Modules and effects

Start application files with `module` so Lean can skip loading declarations
used only by VIR's implementation. Import the bindings you use. If you also
write metaprograms, import their Lean dependencies explicitly. For example,
use `meta import Lean.Elab.Command` for command elaborators. If your code calls
`Vir.HostValidation.analyzeHostImport`, add `import Vir.Compiler.HostValidation`.
Declaring a binding with `@[vir_js]` needs no extra compiler import.

| Import | Scope | Purpose |
| --- | --- | --- |
| `Vir.Attributes` / `Vir.ExternFallback` | Supported | `@[vir_export]`, `@[vir_startup]`, and `vir_extern_fallback` (meta-only). |
| `Vir.Resources.Assets` / `Vir.Resources` | Supported | `include_vir_assets` and pure resource-bundle values (`ResourceSet`, `forSite`). |
| `Vir.Runtime` | Supported | `RuntimeM` and Lean-owned mutable `RuntimeRef` cells. |
| `Vir.Js` | Supported | Exact JS values, collections, keys/tables, functions, Promises, and explicit conversions. |
| `Vir.Package.JsonSafe` | Experimental | Pure native-safe `Vir.ToJsonSafe` instances (`Vir.toJsonSafe`). |
| `Vir.Browser` | Experimental | DOM receivers, events, navigation, SVG, Canvas 2D, WebGL2 ([BROWSER.md](BROWSER.md)). |
| `Vir.React` / `Vir.ProofWidgets.Jsx` | Experimental | Native React 19 components, hooks, and `jsx%{...}` ([REACT.md](REACT.md)). |
| `Vir.Infoview` | Experimental | Live editor widget shell (`Vir.Infoview.Client`/`Panel` provide bindings without embedding the shell; see [INFOVIEW.md](INFOVIEW.md)). |
| `Vir` | Convenience umbrella | Re-exports core interop plus experimental browser/React/ProofWidgets helpers. |

| Effect | Operations |
| --- | --- |
| `RuntimeM` | Allocate/inspect JS values, update `RuntimeRef`, call state setters, run host bookkeeping. Not `IO`: Lean's `IO` functions do not type-check in it. |
| `Browser.DomM` | Read/mutate the DOM, handle events, manage React roots (`RuntimeM` lifts into `DomM`). |
| `React.ReactM` | Transparent `RuntimeM` alias for React construction and hooks. |

- `RuntimeM`, `DomM` and `ReactM` support Lean `try`/`catch`/`finally`, `<|>`
  and `throw` with one error type, `Lean.Vir.Error`: a Lean error
  (`throw (.new "…")`) or a thrown JavaScript value (`.js value`), as in
  TypeScript. Read a caught error with `e.name?`, `e.message` and `e.as? View`,
  such as `e.as? DOMException` ([JS_EXCEPTIONS.md](JS_EXCEPTIONS.md)). Native code, such as a
  `lake test` program, runs an action with `RuntimeM.run` / `DomM.run`.
- `RuntimeRef α` (`new`, `get`, `set`, `modify`, `modifyGet` in `RuntimeM`)
  holds Lean-owned mutable state shared across callbacks. Create one for the
  whole program with `initialize counter : RuntimeRef Nat ← (RuntimeRef.new 0).run`.

## JavaScript values and collections

Nominal views (`Js.String`, `Js.Object`, `Js.Array α`, `Js.Uint8Array`,
`Element`, etc.) and parameterized `Js α` carry exact JavaScript values without
copying. `js#"text"` is a plain `Js.String`, so it needs no `←`. Lean converts it
the first time it is used and keeps it. Convert computed Lean strings with
`← name.toJs`, which costs time each time it runs (bind once when reused):

```lean
import Vir.Js
open Lean.Vir
open scoped Lean.Vir.Js

def labelProps (name : String) : RuntimeM Js.Object := do
  let label ← name.toJs
  js%{ "role" := js#"note", "title" := label, "aria-label" := label }
```

Declare the type of an object with `js_object`, like a TypeScript `interface`.
Names, types and missing properties are then checked, and the editor completes
names inside `js%{ }`:

```lean
import Vir.Js
open Lean.Vir
open scoped Lean.Vir.Js

js_object LabelProps where
  title : Js.String
  delay? : Float
  "data-*" : Js.String

def label (title : Js.String) (delay : Option Float) : RuntimeM LabelProps :=
  js%{ title, delay, "data-kind" := js#"label" }

def renamed (props : LabelProps) (title : Js.String) : RuntimeM LabelProps :=
  js%{ ...props, title }

def slower (props : LabelProps) : RuntimeM LabelProps := do
  let delay ← props.delay
  js%{ ...props, delay := delay.getD 0 + 1 }
```

| Lean | TypeScript |
| --- | --- |
| `js%{ title, delay := 2 }` | `{ title, delay: 2 }` |
| `js%{ delay }`, where `delay` is an `Option` | `{ ...(delay !== undefined && { delay }) }` |
| `js%{ delay := if c then some 2 else none }` | `{ ...(c && { delay: 2 }) }` |
| `js%{ "data-x" := value }` | `{ "data-x": value }` |
| `js%{ ...base, title }` | `{ ...base, title }`; `base` may be an `Option` |
| `js%{ ...(if c then some base else none) }` | `{ ...(c && base) }` |
| `js_object Wide extends LabelProps where` | `interface Wide extends LabelProps` |

Properties use `:=`, not `:`.

- **One object per run:** a value of a `js_object` type is the JavaScript object
  itself, so passing it on keeps its identity. Each time `js%{ }` runs, it
  creates a new object: build it once and reuse it where identity matters, as
  for a memoized React child.
- **Open objects:** with the type `Js.Object` or `Js.Any`, names are not checked.
  A literal needs a type where its use does not give one, as in a `let` or an argument
  of a generic function such as `Js.JSON.stringify`.
- **Missing values:** an optional property takes an `Option`, and `none` adds nothing. So
  `js%{ ...base, delay := none }` keeps the `delay` of `base`, where TypeScript's
  `{ ...base, delay: undefined }` would erase it. To erase it, declare the property with a
  type such as `Js.UndefinedOr Float` and write `undefined`. In `deps#[ ]`, where the
  position matters, `none` is `undefined`. `js#[ ]` takes no `Option`.
- **Effects:** `←` inside a literal runs where it is written, after the values before it.
  For properties that need work only sometimes, start with `let mut props ← js%{ ... }`
  and add them under an ordinary `if`, with `props ← js%{ ...props, ... }`. A `return` inside a value ends the literal,
  not the function around it.
- **Copies:** `...base` copies before the values after it run, as in JavaScript. In an
  object with a declared type, `base` needs a declared type too, and the properties that
  both have must agree on their types. As in TypeScript, the copy includes properties that
  the object has but its declared type does not mention. Such a property can replace one
  that you wrote before the spread, even with a value of another type, so write your own
  properties after it: `js%{ ...base, count := 12 }`. An optional property that you do not
  write can also come from there.
- **Property values:** JavaScript values, `Bool` and `Float` work directly. Write constant
  text as `title := js#"Save"`, and convert Lean text with `← text.toJs`. An instance of `Js.Property` adds a type of your
  own: `instance : Js.Property Seconds (Js Float) := ⟨(JsValue.ofFloat ·.value), fun n => return ⟨← JsValue.toFloat n⟩⟩`.
  It says how to write the value and how to read it back, and must not hide an expensive
  conversion.
- **Reading:** `← props.title` gives the declared type, and an `Option` for an optional
  property, so `delay := ← props.delay` passes it on. Reading does
  not check data that came from outside, or that was written through `Js.Object.set`.
- **Choices:** a type such as `RequestMode`, TypeScript's `"cors" | "no-cors" | ...`, has a
  constant for each choice, as in `mode := .cors`. A value is the JavaScript string itself, so
  compare it with `← Js.strictEqual mode RequestMode.cors`.
- **String interpolation:** With `open scoped Lean.Vir.Js`,
  `js#!"Count: {count}"` formats native `Js` values using JS template-string
  conversion left-to-right (no Lean `ToString`; `{← action}` for effectful
  holes; auto-lifted in `js%{}`/`js#[]`/`jsx%{}`).
- **Identity, keys & tables:** `Js.strictEqual` is `===`. `Js.typeof`,
  `Js.encodeURIComponent`, `Js.decodeURIComponent`, `Js.Array.isArray`,
  `Js.Object.keys`, `Js.Object.hasOwn`, and `Js.JSON.parse` delegate directly
  to native JS. Use `Js.Object.Key.fromString` for reusable native object keys
  and `Js.Number.IndexTable.create` for caller-owned native index tables
  (avoiding repeated key/index conversion in hot loops).
- **One-off method calls:** `Js.Object.callMethod receiver key args` reads the
  property `key : Js.String` once, binds `this` to `receiver`, and passes
  `Js.Array Js.Any` (prefer typed bindings for known signatures).
- **Collections:** Indexed by full element view (`Js.Array Element`,
  `Js.NodeList Element`, or Lean `Array Element`). `for x in list do ...` loops over
  a `Js.Array` or `Js.NodeList` as `for...of` does, reading each entry when the loop
  reaches it. It ignores a custom `Symbol.iterator`. `Js.NodeList.toArray` copies
  to `Js.Array α`; `toLeanArray` materializes a Lean `Array α`. `Js.Array.get`
  takes a `Float` index (unchecked: sparse/missing slots remain `undefined`);
  `Js.NodeList.item` returns `Js.Nullable`. `filter`, `find`, `some`, `every`,
  `forEach`, `map`, and `join` delegate natively (`find` visits holes; the
  others skip them; no `thisArg`).
- **Opaque Lean state:** `JSL α` (`LeanRef.toJSL` / `fromJSL`) stores a Lean
  value in an ordinary JS object bound to the current runtime
  ([OPAQUE_LEAN_STATE.md](OPAQUE_LEAN_STATE.md),
  [HOST_BINDINGS.md](../reference/HOST_BINDINGS.md#lean-backed-javascript-values)).

## Explicit conversions, narrowing, and functions

All `JsValue` pairs run in `RuntimeM`:

| Lean | JS | Pair |
| --- | --- | --- |
| `String` | Primitive string | `JsValue.ofString` / `toString` |
| `Nat` | Nonnegative `bigint` | `JsValue.ofNat` / `toNat` |
| `Bool` | Boolean | `JsValue.ofBool` / `toBool` |
| `Float` | Number | `JsValue.ofFloat` / `toFloat` |

- **`Nat` vs JS numbers:** `JsValue.ofNat` produces `bigint` (rejected by plain
  `JSON.stringify`). For safe-integer JS numbers (`0..9007199254740991`), use
  `JsValue.ofNatNumber? : Nat → RuntimeM (Option (Js Float))` (returns `none`
  above `MAX_SAFE_INTEGER`).
- **Widening & narrowing:** under `open scoped Lean.Vir.Js`, any JavaScript value
  fits where `Js.Any` is expected: `port.postMessage payload`. It is the same
  value, so this costs nothing. Lean values still need a conversion. It works in
  one direction only, like TypeScript's `unknown` and not like `any`: a `Js.Any`
  never becomes another type by itself. A promise or a value that may be `null`
  also fits, so take its value first. Give a mixed list its type, as in
  `let list : Js.Array Js.Any ← js#[port, buffer]`. `Js.erase` widens a value
  where Lean cannot tell that `Js.Any` is expected. Narrow
  `Js.ObjectRef` views with `x.as? View`, or narrow `Js.Any` with `Js.cast?` /
  `Js.cast` (returning `Option` / `Except Js.TypeConvError` using a `Js.Cast`
  instance, preserving identity).
  `Js.String.fromAny`, `Js.Number.fromAny`, and `Js.Boolean.fromAny` check
  primitive kinds without coercing boxed primitives (throwing `TypeError` on
  mismatch; `isString`/`isNumber`/`isBoolean` return `Bool`).
- **Optional callbacks:** `Js.Function.isFunction` tests `typeof value === "function"`.
  Use it for a React prop such as `retry={failed && onRetry}`, which is `false`
  when there is no callback. A class also passes, and the arguments are not checked.
- **Printing a number:** a JavaScript number is a `Float`, so `s!"HTTP {status}"` gives
  `HTTP 404.000000`. Convert a whole number first: `s!"HTTP {status.toUInt16}"`.
- **Nullable / UndefinedOr** — `Js.Nullable α` (`isNull`, `toOption`, `get`,
  `ofOption`) checks for `null` in Wasm. `Js.UndefinedOr α` checks for
  `undefined` in the host, so its `as?` needs a monad that can lift `RuntimeM`,
  such as `DomM`. On either wrapper, `x.as? View` returns `none` for
  its missing value before calling the target's `Js.Cast` check. All other
  values go to that check unchanged. Use `toOption` before narrowing when
  you need to distinguish absence from a failed cast.
  `Js.UndefinedOr (Js.Nullable α)` represents `T | null | undefined`.
- **Functions & callbacks:** `Js.Function0`–`Js.Function3` represent native JS
  functions (`f.call` / `f.callVoid` with no `this`). Convert Lean closures
  explicitly with `Js.Function.ofLean0`/`ofLean`/`ofLean2`/`ofLean3` and their
  `*Void` variants (void `Unit` returns JS `undefined`). For browser/React
  abort guards, experimental `Vir.Browser` exports `Js.Function.unlessAborted`
  taking a `Browser.AbortSignal` and a **unary void** callback
  (`Js.Function1 α Unit`; see [REACT.md](REACT.md#cancellation)).
- **Native primitive operations:** `Js.String` (`equal`, `concat`, `slice`,
  `includes`, `startsWith`, `endsWith`, `trim`, `toLowerCase`, `toUpperCase`,
  `indexOf`/`lastIndexOf`, `split`, `replace`/`replaceAll` — UTF-16 code units
  throughout), `Js.Number` (on `Float`: `add`/`sub`/`mul`/`div`/`rem`/`neg`/
  `equal`/`lt`/`le`/`isNaN`/`isFinite`/`isInteger`/`toString`), `Js.Nat`
  (nonnegative `Js Nat` bigint: `add`/`mul`/`equal`/`lt`/`le`/`toString`),
  `Js.Boolean` (on `Bool`: `not`/`equal`).
  `Js.Number.toString` and `Js.Nat.toString` return native `Js.String` (accepting
  optional radix) without decoding into Lean.

### Native promises

Host imports are synchronous; native Promises cross unawaited as `Js.Promise α`.
- `Js.Promise.resolve` (unwraps nested Promises; pass `Js.erase value` for
  opaque values or custom thenables), `Js.Promise.reject`, and `Js.Promise.all`
  delegate to native `Promise`.
- `promise.then fun value => ...` and `promise.catch fun e => ...` take
  ordinary Lean callbacks in `RuntimeM`, `ReactM` or `DomM`:

  ```lean
  let data ← response.then fun r => do
    if !(← r.getOk) then throw (.new "Request failed")
    r.json
  let shown ← data.then render
  discard <| shown.catch fun e => do showError (← e.message)
  ```

  As in JavaScript, a callback can return a value, a promise, which is
  followed, or nothing. An error it throws rejects the new promise. In `catch`,
  `e` is the `Error` that [`try … catch e`](JS_EXCEPTIONS.md) gives, and
  `throw e` keeps the original value. A `catch` callback returns the promise's
  own type. Convert Lean values before returning them, for example with `toJs`.
  To fail, use `throw` rather than returning `Js.Promise.reject`.

  As in TypeScript, the result type follows the type you return. If you return a
  promise as a less precise type, such as `Js.ObjectRef` or a type variable, JavaScript still
  follows it, so the new promise holds its value and not an object. Return
  `Js.erase promise` from `then` and narrow the result with `Js.cast?` when the type is
  unclear. To do so in `catch`, first widen its promise with
  `promise.then fun value => return Js.erase value`.
- For a cancellable task, use [`Browser.DomM.onSettled` and
  `Browser.DomM.onRejected`](REACT.md#cancellation) with the same signal. The
  latter guards recovery on a `Js.Promise Js.Undefined` before entering Lean.
- For callbacks that are already native functions, `thenValue`, `thenPromise`,
  `thenVoid`, `catchValue`, `catchPromise`, `catchVoid`, `thenValueWithRejection`, and
  `thenVoidWithRejection` attach exact `Js.Function1` values. Fulfillment views are static contracts (VIR does
  not compute `Awaited` or validate settled payloads). For delayed handlers in
  browser/React apps, guard unary void callbacks (`Js.Function1 α Unit`) with
  `Vir.Browser`'s `Js.Function.unlessAborted` ([REACT.md](REACT.md#cancellation)).

## Packages and host imports

See [Application setup](APPLICATION_SETUP.md) for `@[vir_export]`,
`@[vir_startup]`, and `vir_extern_fallback`, and
[JS_VALUES.md](../reference/JS_VALUES.md) for exported value shapes.

Ordinary `@[vir_js "target.name"]` host imports accept up to **15** JS value
arguments (erased type parameters and world tokens are separate) over `Unit`,
`Bool`, `Float`, exact `Js`/nullable values, and top-level monomorphic
callbacks. Host imports execute synchronously and match a key in `hostBindings`:

```lean
public import Vir.Js
open Lean.Vir

@[vir_js "app.greetHost"]
opaque greetHost (name : Js.String) : RuntimeM Js.String

@[vir_export]
public def greet (name : String) : RuntimeM String := do
  JsValue.toString (← greetHost (← name.toJs))
```

```js
const program = await createProgram({
  runtimeManifestUrl, programPackUrl,
  hostBindings: { "app.greetHost": name => `Hello, ${name}` },
});
```

See [fixtures/HostInterop.lean](../../fixtures/HostInterop.lean) for full
callback and DOM host-import examples,
[JS_EXCEPTIONS.md](JS_EXCEPTIONS.md#which-failures-are-catchable)
for synchronous error handling, and
[HOST_BINDINGS.md](../reference/HOST_BINDINGS.md#custom-targets) for lifecycle
and rollback rules.

For decoding structured JSON-RPC/`fetch` replies inside Lean, pair server-side
`deriving Vir.ToJsonSafe` / `Vir.toJsonSafe` (or
`Vir.Interface.JsonSafeWriter.generateJson`) with client-side `Js.FromJsonSafe`
and `Js.decode?` ([JSON_SAFE_CODECS.md](JSON_SAFE_CODECS.md)).

## Troubleshooting

Inspect a module's generated package report by running `lake build +<Module>:vir`
and opening `.lake/build/vir/module-sets/<Module>.report.md` (or
`.lake/build/vir/programs/<Module>.virprogram.report.md` when resource
packaging fails):

| Report section or symptom | What to check |
| --- | --- |
| `JavaScript Host Imports` | Declaration and target string were collected. |
| `Package Diagnostics` | Argument/result types and callback shapes fit the boundary. |
| `Missing Native Extern Registrations` | Lean IR closure reached an unsupported native extern (add `vir_extern_fallback` if the `@[extern]` has a Lean body; a JS provider cannot supply a native extern). |
| Missing host import at runtime | Target string matches `hostBindings` and the right browser/React provider is installed. Pass [`requireHostBindings: true`](../reference/JS_RUNTIME_API.md#host-bindings) to list all missing targets at creation. |
| Returned Promise rejected during lowering | Declare an exact `Js` result; synchronous host calls cannot await Promises. |
