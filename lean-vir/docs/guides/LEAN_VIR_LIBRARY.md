# Vir Library

This guide covers core interop and experimental conveniences. DOM, React/JSX,
widgets and broad generated JS bindings are outside the official
[support scope](../SUPPORT.md), even when included by `import Vir`.

Import `Vir.*` modules to use APIs in the `Lean.Vir.*` namespace. These APIs
call JavaScript while Lean runs through VIR's Wasm interpreter. This guide
helps choose modules, effects and value representations; use the
[binding reference](../SHIPPED_BINDINGS.md) for exact generated signatures and
upstream TypeScript correspondences.

Shipped host declarations are generated from `Vir/**/*.bindings.json` into
`Vir/**/Generated.lean`. Authored modules provide types and Lean helpers.
Change the binding configuration when changing a generated declaration; the
[binding translation contract](../reference/BINDING_MODALITIES.md) explains conversions,
effects and reviewed protocol operations.

## Choose a boundary representation

See [Data boundaries](DATA_BOUNDARIES.md) for the decision map across
in-memory handles, native calls, and JSON-safe wire codecs.

Keep the three value kinds distinct: `String` (Lean value), `Js.String` (exact
JavaScript string handle), and `JSL String` (opaque runtime-local carrier
holding a Lean string). Use `String.toJs` and `JsValue.toString` to convert between
`String` and `Js.String`, and `LeanRef.toJSL` / `fromJSL` to keep Lean state
opaque in JavaScript. For explicit JSON transport or Lean-side RPC decoding
(`Js.decode?`), use the experimental
[JSON-safe codecs](../design/JSON_SAFE_VALUE_CODEC.md).

Passing a DOM or React value through a nominal `@[vir_js_interface]` view uses
core reference interop; the DOM or React operation itself remains experimental.
Choose focused imports below when useful; the umbrella import is a convenience,
not a support classification.

## Modules And Effects

| Import | Use it for |
| --- | --- |
| `Vir` | Convenience umbrella for core interop, package markers and experimental browser/React/ProofWidgets helpers. |
| `Vir.Runtime` | `RuntimeM` and Lean-owned mutable `RuntimeRef` cells. |
| `Vir.Js` | Exact JavaScript values, collections, functions, Promises and explicit conversions. |
| `Vir.Browser` | Experimental DOM receivers, events, timers, animation and canvas. |
| `Vir.React.Core` | Experimental native React nodes, roots, components and hooks. |
| `Vir.React` | Convenience import for experimental native React bindings. |
| `Vir.ProofWidgets` | Experimental HTML/JSX notation over native React values. |
| `Vir.Infoview` | Experimental widget shell, native panel props, RPC and local editor capabilities. |
| `Vir.Attributes` / `Vir.ExternFallback` | Package markers / explicit use of a Lean extern reference body. |

Choose the effect according to the operation:

| Effect | Operations |
| --- | --- |
| `RuntimeM` | Allocate or inspect JS values, update `RuntimeRef` cells, call state setters and perform runtime bookkeeping. |
| `Browser.DomM` | Read or mutate the DOM, handle events, and manage React roots. |
| `React.ReactM` | Transparent `RuntimeM` alias naming React construction and hooks. |

`RuntimeM` (also spelled `ReactM`) lifts into `DomM`. Both effects support
Lean `try`, `catch` and `finally`. An untyped handler selects `IO.Error`.

When migrating code that used `unfold RuntimeM` to run `IO`, keep ordinary
`IO` actions in the enclosing `IO` block. Use `RuntimeM.run` or `DomM.run` to
run the runtime action there. `RuntimeM` now uses `EIO RuntimeFailure`
internally and has no implicit lift from `IO`.
Catch JS exceptions inside the runtime action. Once a JS exception escapes
through `RuntimeM.run`, catching the resulting `IO.Error` in the surrounding
`IO` code cannot clear the failure reported to JavaScript.

Use `catch e : Js.Exception` for synchronous throws from the built-in
`Js.JSON.parse` and `Js.decodeURIComponent` providers. The original value
is available as `e.value : Js.Any`. Other providers, including wrappers
around these functions, can still throw. Catching the resulting `IO.Error`
in Lean cannot make the JS call succeed. See the [recovery contract and
custom binding example](../design/JS_EXCEPTIONS.md).

The source-level `react`
classification remains available to tooling; it does not enforce purity or
hook ordering, and requires no separate monad implementation.

`RuntimeRef α` holds Lean-owned mutable state shared by callbacks. Its
`new`, `get`, `set`, `modify` and `modifyGet` operations run in
`RuntimeM`; replacing the contents follows Lean reference counting.

Repository package commands build the library automatically.
The optional [Infoview integration](INFOVIEW.md) embeds the widget from the
selected runtime pack. Downstream projects can run `lake build VirInfoview`
without installing npm. See [Lake integration](PACKAGES.md) for setup.

## JavaScript Values And Collections

`Js α` carries an exact JavaScript value with a phantom parameter for its
expected shape. Nominal views such as `Js.String`, `Element`, and
`Js.Uint8Array` also preserve the underlying JavaScript value.

Use `js#"text"` for literals and `← name.toJs` for a computed Lean `String`.
Both perform the same explicit conversion as `JsValue.ofString` in `RuntimeM`.
If you already have a `Js.String`, pass it directly. Bind the converted value
once when you need it in several places.

```lean
import Vir.Js
open Lean.Vir
open scoped Lean.Vir.Js

def labelProps (name : String) : RuntimeM Js.Object := do
  let label ← name.toJs
  js%{ "role" := js#"note", "title" := label, "aria-label" := label }
```

Operations such as `label.trim` and `label.length` use the native string.
Use `JsValue.toString` to decode it to Lean's `String`.

The primary inheritance chain supports dot notation and argument coercion.
For example, an `HTMLCanvasElement` can call `getAttribute` and can be
passed to an operation on `DOMNode`. Mixins provide methods and explicit
parent projections. Checked downcasts use the native object brand.

Register and remove listeners with `target.addEventListener event listener` and
`target.removeEventListener event listener`. Both default to `capture := false`.
For a capture listener, pass `true` to both calls and reuse the exact listener.
`Js.strictEqual` compares the original JavaScript values with `===`.

`Js.typeof` and `Js.Array.isArray` apply the native checks without asserting an
element type. `Js.Object.keys` returns the native array of own enumerable string
keys. `Js.Object.hasOwn` checks a string key, including non-enumerable own
properties. `Js.JSON.parse` takes `Js.String` and returns the native value as
`Js.Any`. An uncaught `SyntaxError` propagates to the JavaScript caller.
The runtime can still accept another call after that error.

Use `JSL α` when JavaScript should store an opaque Lean-owned value.
`LeanRef.toJSL` creates this carrier and `LeanRef.fromJSL` recovers the
Lean value. `JSL α` abbreviates `Js (LeanRef.Handle α)`: a `JSL String`
stores a Lean string, whereas `Js.String` is a JavaScript string. Frameworks
store these carriers as ordinary JS objects. The
[host lifetime contract](../reference/HOST_BINDINGS.md#lean-backed-javascript-values)
owns foreign-root retention, collection, invalidation and disposal.

JavaScript collections are indexed by the full Lean view of an element.

| Type | Container and entries |
| --- | --- |
| `Js.Array Element` | Native JavaScript array whose entries use `Element`. |
| `Js.NodeList Element` | Native DOM NodeList whose entries use `Element`. |
| `Array Element` | Lean-owned array containing handles to the exact JS elements. |

`Js.NodeList.toArray` copies the JavaScript container into a `Js.Array α`;
it does not materialize a Lean array. `Js.Array.toLeanArray` and
`Js.NodeList.toLeanArray` explicitly produce a Lean `Array α`. The resulting
entry handles remain usable when the source collection is no longer reachable.

Use `Js.Array.get` with a `Float` index for native indexing.
Its result type follows the array's element parameter; native sparse or missing
slots still contain `undefined`. `Js.NodeList.item` also takes a `Float`
index and returns `Js.Nullable`; convert its result explicitly with
`Js.Nullable.toOption` when a Lean `Option` is needed. Collection lengths are returned as `Float`.

`Js.Array.filter`, `find`, `some` and `every` forward native predicates. Their
results may have any JS shape: JavaScript truthiness decides the match.
Callbacks receive value, number index and the original array; unary native
functions can be used with an explicit predicate-result shape, for example
`Js.Array.filter (β := Js Bool) values predicate`. `find` returns `Js.UndefinedOr α` and visits
holes; the other predicates and `forEach` skip them. `forEach` takes a void
callback. `join` takes a `Js.UndefinedOr Js.String` separator (`undefined` uses
the native comma default). No intermediate Lean array is constructed.
These signatures select ordinary predicates, not TypeScript type-guard
narrowing overloads, and leave `thisArg` at its native default.

## Explicit Conversions

`JsValue` converts between Lean values and their JavaScript representations.
All of these conversion pairs run in `RuntimeM`:

| Lean value | JavaScript value | Conversion pair |
| --- | --- | --- |
| `String` | Primitive string | `ofString` / `toString` |
| `Nat` | Nonnegative `bigint` | `ofNat` / `toNat` |
| `Bool` | Boolean | `ofBool` / `toBool` |
| `Float` | Number | `ofFloat` / `toFloat` |

`JsValue.ofNat` preserves arbitrary precision as a JavaScript `bigint`.
`toNat` requires that representation and rejects JavaScript numbers and
negative bigints. Plain `JSON.stringify` rejects bigint values, including
inside records; they are not JSON wire numbers. When an API requires a number,
check its range before converting to `Float`: `ofFloat n.toFloat` alone
does not preserve arbitrary `Nat` precision.

`JsValue.ofNatNumber? : Nat → RuntimeM (Option (Js Float))` returns `some`
of the exact JavaScript number for `0..9007199254740991`, and `none` above
that range. It checks the bound in `Nat` before Float conversion, rejecting
even exactly representable larger integers because they exceed the
safe-integer range.

These host-value conversions are distinct from the
[structural export representation](JS_API.md#calls-and-manifest) used when
JavaScript calls a Lean entrypoint. Automatic Nat export results also use bigint,
including values nested in records and collections and returned from callbacks.

For values whose shape is unknown, `Js.erase` forgets the static view
and returns the same value as `Js.Any`, including JS primitives, `null` and
`undefined`. `Js.cast` uses the predicate and effect selected by a `Js.Cast`
instance. Its result is `Except Js.TypeConvError target` inside that
effect. A successful check preserves identity.

Dynamic `Js.Object.get` returns `Js.Any`, including `undefined` for a
missing property. Prefer a generated getter for a known field contract.
`Js.String.fromAny`, `Js.Number.fromAny` and `Js.Boolean.fromAny` check the
primitive kind and return the exact value, throwing `TypeError` for other
kinds. They do not coerce or accept boxed primitives. Their `isString`,
`isNumber` and `isBoolean` predicates return `Bool`.
The corresponding `Js.Cast RuntimeM` instances support `Js.cast?` and
`Js.cast` when absence or a Lean error value is preferable to an exception:

```lean
let number : Option (Js Float) ← Js.cast? unknown
```

These checks establish only the JavaScript primitive kind: `NaN`, infinities
and negative zero are all numbers and remain unchanged.

`Js.Nullable α` represents native `null` or a value with view `α`.
`Js.Nullable.isNull` and `toOption` inspect the borrowed resource in Wasm.
`toOption` preserves the original resource when present. `Js.Nullable.get`
uses a proof that the value is present to make the same identity conversion.
`ofOption` constructs native null when needed.

`Js.Function0` through `Js.Function3` describe exact JavaScript functions.
`f.call` and `f.callVoid` invoke the signature's arity directly without a
`this` receiver. The latter discards the native return. A value-returning call
can return a rooted JavaScript `undefined`.
The shape parameters describe full Lean boundary views, such as `Js α` and
`Unit`, not just the inner JavaScript shape. Lean-closure conversion is
explicit: `ofLean`/`ofLeanVoid` (unary), `ofLean0`/`ofLean0Void` (nullary),
and `ofLean2`/`ofLean2Void`, `ofLean3`/`ofLean3Void`. A void callback's Lean
`Unit` result becomes JavaScript `undefined`, not a transported unit object.
The ternary constructors support native array value/index/source callbacks.

## Native Primitive Operations

These operations follow the selected JavaScript semantics. Direct number and
boolean arguments and results use Lean `Float` and `Bool`. Strings and nonnegative
bigints use exact JavaScript resources.

| Surface | JavaScript domain | Operations |
| --- | --- | --- |
| `Js.String` on `Js.String` | UTF-16 string | `equal`, `concat`, `slice`, `includes`, `startsWith`, `endsWith`, `trim`, `toLowerCase`, `toUpperCase` |
| `Js.Number` on `Float` | Number | `add`, `sub`, `mul`, `div`, `rem`, `neg`, `equal`, `lt`, `le`, `isNaN`, `isFinite`, `isInteger`, `toString` |
| `Js.Nat` on `Js Nat` | Nonnegative bigint | `add`, `mul`, `equal`, `lt`, `le`, `toString` |
| `Js.Boolean` on `Bool` | Boolean | `not`, `equal` |

Predicates return `Bool`. Equality is JavaScript `===`, so `NaN` is unequal to itself
and positive and negative zero compare equal. Number arithmetic preserves
infinities, negative zero and `NaN`; `rem` is `%`, not mathematical modulo.
The bigint surface intentionally excludes operations such as subtraction
that would leave its nonnegative domain.

String methods preserve UTF-16 code units, including lone surrogates.
`slice` takes native number indices and an explicit `Js.UndefinedOr (Js Float)`
end. `concat` takes one string. Search predicates, `indexOf`, and `lastIndexOf`
use the native default positions. The index methods return
`Option Nat` UTF-16 offsets. `split` takes a string separator and returns a
native `Js.Array Js.String`. `replace` and `replaceAll` take a string search
and replacement, including ordinary JavaScript replacement substitutions.
`Js.encodeURIComponent` and `Js.decodeURIComponent` keep their values
in `Js.String` and propagate native `URIError`. These methods operate on
JavaScript strings throughout.

Use `Js.Object.callMethod receiver key args` for one-off native method calls.
It reads the property once, binds `this` to the same receiver, and passes the
native `Js.Array Js.Any` as arguments. The return is `Js.Any` and native
exceptions propagate. Use typed bindings for known method signatures.

Use Lean control flow for Boolean short-circuiting.

`Js.Number.toString` and `Js.Nat.toString` return native strings and accept
an explicit `Js.UndefinedOr (Js Float)` radix. They use the native method, including
its range errors. Unlike `JsValue.toString`, they do not decode into Lean.

With `open scoped Lean.Vir.Js`, `js#!"Count: {count}"` interpolates native
`Js` values using JavaScript template-string conversion. Holes evaluate and
convert once, left-to-right; exceptions propagate (including Symbol rejection).
Use `{← action}` for an effectful hole. Literal text uses Lean interpolation
escapes; no Lean `ToString` instance is used. Like `js#"text"`, this notation
is an action, automatically lifted in native object/array construction and JSX
attributes; elsewhere write `← js#!"Count: {count}"`.

`Js.Promise.catchValue` receives a `Js.Any` rejection value and recovers
to the original Promise's result type. Check rejection values before typed
use. See the [RPC and Promise guide](INFOVIEW.md) for
continuations, cancellation and exact server-reference graphs.

## Packages And Host Imports

`@[vir_export]` selects a declaration for JavaScript calls;
`@[vir_startup]` selects an exported zero-argument, `Unit`-returning
startup hook. Import `Vir.Attributes` directly or through `Vir`.
[Packages](PACKAGES.md) covers registration, marker validation, visibility,
generation and loading; [module inputs](../reference/GENERATE_PACKAGE.md#input-contract)
explains compiled and live snapshots.

`Vir.ExternFallback` provides `vir_extern_fallback` for explicitly packaging
a transparent extern's Lean reference body without changing native compilation.
Use the [fallback workflow](PACKAGES.md#use-a-lean-extern-reference-body)
for its restrictions and ownership rules.

Exported Lean functions may use the implemented
[structural interface types](../reference/IRPKG_FORMAT.md#interface-descriptors).
Automatic conversion of records and custom inductives remains experimental as
described above; arrays inherit the support status of their elements.
Ordinary `@[vir_js "target.name"]` host imports have a narrower boundary:
`Unit`, `Bool`, `Float`, exact `Js`/nullable values, and top-level Lean callback arguments
whose arguments and result can use the same immediate scalars and JS resources.
Nested callbacks
and polymorphic callback signatures are unsupported. Conversion operations are
separately marked with `@[vir_js_explicit_conversion]`; ordinary bindings
require an explicit conversion for other Lean scalars and structures.

Each host call can pass up to 15 JavaScript value arguments. Leading erased
type parameters and the world token of effectful calls are separate IR
parameters. Exported entrypoints with erased type parameters require a concrete
wrapper.

Host calls execute synchronously. A native Promise can cross as an exact
`Js` result, but the dispatcher does not await it. A host import is separate
from a native extern registration: its target must match a JavaScript provider
key. Follow [custom host targets](../reference/HOST_BINDINGS.md#custom-targets) and
[JavaScript runtime composition](JS_API.md#host-bindings) for provider setup.
[HostInterop](../../examples/HostInterop.lean) supplies executable Lean examples.

For parsed structured replies, `Js.decode?` uses the selected
`Js.FromJsonSafe` instance. Derive a decoder for a closed type, then decode
`Array` or `List` of that type from a JavaScript array with the built-in
instances. They decode in order and report the zero-based index of the
first failing element. Pair the decoder with a
`Vir.Interface.JsonSafeWriter.generateJson` server writer to preserve tagged
options and exact integers.
[Structured typed replies](INFOVIEW.md#structured-typed-replies)

### Native promises

`Js.Promise.resolve` and `Js.Promise.reject` use the native constructors.
`resolve` infers the fulfillment view for primitive inputs, recursively
unwrapping native promises and retaining `Nullable` and `UndefinedOr`.
For an opaque value or a custom thenable, pass `Js.erase value` to get a
`Js.Promise Js.Any` and narrow the fulfillment value as needed.
`Js.Promise.all` takes a `Js.Array (Js.Promise α)` and fulfills with a
`Js.Array α` in input order. Rejections preserve the exact reason.
`catchPromise` recovers through a returned promise with the same fulfillment
view. Native resolution assimilates thenables. The fulfillment view is a
static contract, and VIR does not check the eventual payload.

## Browser And Widget Workflows

`Animation.requestAnimationFrame` passes the browser timestamp to its Lean
callback as a `Float` and returns the native animation frame token.

Browser methods take explicit JS receivers. `Document.current` and
`Console.current` separately obtain host-global objects; helpers ending in
`String` convert Lean text while keeping receiver selection explicit.
Checked operations such as `EventTarget.asElement`,
`KeyboardEvent.fromEvent` and `ElementCSSInlineStyle.fromElement` preserve
the input identity on success. See the [binding reference](../SHIPPED_BINDINGS.md)
for the full DOM and canvas surface.

`AbortController.create`, `getSignal` and `abort` expose the native
controller, signal and no-reason abort operation. Dropping a handle or disposing
VIR does not abort the controller. Applications also remove native DOM listeners
using their exact receiver, event name and function identity; see
[active-resource ownership](../reference/HOST_BINDINGS.md#active-resources).

Use `DomM.thenValue`, `DomM.thenPromise`, `DomM.thenVoid`, or
`DomM.catchPromise` to attach a Lean DOM action to a native promise.
`DomM.onSettled` attaches a DOM action to each settlement branch and returns
the native chain, which resolves to undefined when the selected action
succeeds. Use `DomM.domCallback` and `DomM.domAction` when you need the
native callback itself. `DomM.observeResize` registers one
element with a DOM callback and returns the observer. Store it for the
lifetime of the registration and call `disconnect` on cleanup.

`DOMParser.create` creates a native parser. Its `parseFromString` takes the
source and MIME type as `Js.String` values and returns a native `Document`.
For example, use `text/html` for HTML and `application/xml` for XML. The
browser validates the MIME type and reports malformed XML in the returned
document. `URL.createAbsolute` takes a standalone URL string, while
`URL.create` takes a URL and base. `URL.setHash` uses the browser's fragment
encoding. The current SDK uses resource compatibility 24.

### Browser navigation

`Window.getHistory` returns the window's native history. `History.pushState`
adds an entry and `History.replaceState` updates the current one. Both take
an exact JS state value, the browser's unused title string, and a
`Js.Nullable Js.String` URL. Pass native null to keep the current URL, or
pass a URL string for the browser to resolve. History length, state cloning and
same-origin URL checks follow the browser. `back`, `forward`, and `go`
start traversal. Observe completion with the window's ordinary
`addEventListener` and the event name `"popstate"`. Narrow the event using
`PopStateEvent.fromEvent` and read its state with `getState`.

`Location` exposes the live URL parts as `Js.String`. Use `setHash` for a
fragment update, `setHref` or `assign` for navigation, and `replace` to
replace the current history entry. `DOMNode.getBaseURI` exposes the base URL
of any node, including through `doc.getBaseURI` on a `Document`. Narrow an
element with `HTMLAnchorElement.fromElement` or
`Js.cast?` to read or update the resolved anchor `href` and `hash`.
`URL.create relative base` also resolves a reference against a base, and
`URL` exposes its resulting URL parts.

### Browser drawing

`Vir.Browser` exposes pointer and wheel events, native Canvas 2D and SVG
geometry, and the core WebGL2 drawing operations. Narrow an `Event` with
`PointerEvent.fromEvent` or `WheelEvent.fromEvent` to preserve
the same browser object. For SVG, create elements with
`Document.createElementNS` and use `SVGElement.fromElement` first.
Then use `SVGSVGElement.fromSVGElement` or `SVGGraphicsElement.fromSVGElement`
before reading the view box or bounding box. Both
rectangle results expose `SVGRect` coordinates `x`, `y`, `width`, and `height`.
The view box's base value stays live as the element changes.

`Js.Float32Array.ofArray` takes a Lean `Array Float` and applies native
float32 rounding. `Js.Uint16Array` and `Js.Uint32Array` also accept Lean
arrays. All five typed arrays and `Js.ArrayBuffer` support bulk
`ofBytes` and `toBytes`. These operations copy the visible bytes.
Multi-byte elements use the host's byte order and require a whole number of
elements. Typed-array constructors such as `Js.Float32Array.create` take a
`Float` length.

For WebGL2, `HTMLCanvasElement.getContextWebGL2` returns the native context
or null. `Js.Nullable.toOption` checks for null and preserves the same
resource for a present value. Constants such as `WebGL2RenderingContext.TRIANGLES`
are Lean `Float` values that can be passed directly. Typed arrays coerce to
`Js.ArrayBufferView` for `bufferData` and `readPixels`. Readback
mutates the destination view. Use `toBytes` to copy those pixels into Lean.
Release the GPU objects you create with the corresponding WebGL deletion
operations. Dropping Lean handles releases VIR's references.

Drawing methods take positional numbers and booleans. Use `drawImage`,
`drawImageScaled`, or `drawImageRegion` for the position, destination-size,
or source-and-destination rectangle overload. `setLineDash` takes the native
`Js.Array (Js Float)` required by the browser. See the
[binding reference](../SHIPPED_BINDINGS.md) for argument orders and overloads.

The [React guide](REACT.md) owns nodes, roots, component identity and hooks;
[ReactCounter](../../examples/tutorials/ReactCounter.lean) is the small executable
introduction. React providers require the real browser host. The Node wrapper
provides environment-neutral JavaScript-value and console operations only.

`React.Hooks.useId : ReactM Js.String` returns React's native accessibility
ID. Use it inside a component, not as a list key or application identity.

For `Vir.Infoview`, follow [Infoview widgets](INFOVIEW.md#widget-activation)
for activation and the [RPC tutorial](../../examples/tutorials/RpcReferenceWidget.md)
for server calls. `Hooks.useContext (← Infoview.editorContext)` returns the
native editor connection. `EditorConnection.revealPosition` and
`EditorApi.copyToClipboard` / `insertText` return the upstream Promises;
errors remain observable by the caller. There is no clipboard fallback or
Boolean dispatch status. `PanelPosition.toTdpp` delegates to the upstream
conversion when insertion needs an LSP document/position pair. An infoview
factory has type `RuntimeM (React.FunctionComponent Infoview.PanelWidgetProps)`:
React passes those native props directly, while `Infoview.useRpcSession` is the
actual surrounding-context hook. Position coordinates remain JavaScript numbers
as `Js Float`; optional upstream fields remain `Js.UndefinedOr` until an
application explicitly converts them.

## Troubleshooting

Inspect the generated package report when generation fails:

| Report section or symptom | What to check |
| --- | --- |
| `JavaScript Host Imports` | The required declaration and target were collected. |
| `Package Diagnostics` | Argument/result types and callback shapes fit the supported boundary. |
| `Missing Native Extern Registrations` | The Lean IR closure reached a missing native primitive; adding a JS provider does not supply it. |
| Missing host import at runtime | The manifest target string exactly matches its `hostBindings` key and the correct browser/React host is installed. |
| A returned Promise is rejected during lowering | Declare an exact `Js` result; structural or immediate results cannot await settlement in the synchronous dispatcher. |

Use [HARNESS.md](../HARNESS.md) to select the relevant check and its prerequisites.
