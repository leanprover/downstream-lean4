# Experimental Infoview widgets and RPC

Editor widgets, ProofWidgets and RPC integration are experimental and outside the
official [support scope](../SUPPORT.md) and first-release
[application workflow](EMBEDDED_RESOURCES.md). They retain live editor inputs
rather than rebuilding the saved application program.

VIR aims to let Lean-authored browser components use the same React values,
infoview contexts and libraries as TypeScript-authored ProofWidgets components.
RPC is one dependency a widget may use, not a separate widget execution model.

Use [React](REACT.md) for component authoring and the
[RPC tutorial](../../examples/tutorials/RpcReferenceWidget.md) for an executable
client and `@[server_rpc_method]` example. This guide owns editor integration;
[HOST_BINDINGS.md](../reference/HOST_BINDINGS.md) owns foreign-value lifetime and
[HARNESS.md](../HARNESS.md#infoview-rpc-and-lifetime-checks) owns validation commands.

## Widget activation

Use a React 19 Infoview host, such as Lean extension 0.0.246. The host
must map `react`, `react-dom`, `react-dom/client` and `@leanprover/infoview`.
Update older extensions such as 0.0.244 before upgrading VIR. A missing
`react-dom/client` mapping prevents the widget module from loading.

Import `Vir.Infoview`. The [hello widget](../../examples/tutorials/ReactProofWidgetHello.lean)
supplies a `RuntimeM (React.FunctionComponent Infoview.PanelWidgetProps)` factory
and uses `vir_proof_widget View` inside its namespace. The command generates
`createComponent`, `irPackage` and `widgetProps`. The package description contains
exactly one factory `entry` and its required `fingerprint`. `show_panel_widgets` activates the bundled
`Lean.Vir.Infoview.widget` with those props. This path needs no
application-authored JavaScript file.

Use the generated [WidgetProps](../../Vir/Infoview/Widget.lean) when embedding a
widget yourself; its package description carries the required fingerprint. The factory returns:

```lean
RuntimeM (React.FunctionComponent Infoview.PanelWidgetProps)
```

`WidgetProps` identifies the Wasm asset and `IRPackage`; the shell calls
`irPackage.entry` to obtain the component. There is no separate component-entry field.
For each package generation, the default shell loads a fresh runtime with its
own browser bindings and calls the Lean factory to obtain a native function
component. React renders that component in the infoview's existing tree and
passes its native `PanelWidgetProps` without a VIR clone or decode. The binding preserves nested field values; it does not
promise a stable top-level props-object identity across React renders. All
surrounding contexts are inherited without a provider bridge. Prop updates reuse
the component; configuration or changed package bytes replace the component and
remount its subtree. Rendering follows ordinary React render rules and error
boundaries.

The [cleanup contract](../reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal)
distinguishes normal UI release from hard disposal and failed setup.

### Package identity and live editing

`vir_proof_widget` analyzes its factory and dependencies at elaboration time. It
stores a fingerprint in the generated `irPackage` and retains the analyzed IR,
initializers and complete interface manifest in Lean's environment extension.
Imported widgets carry those inputs in their compiled module data. The inputs
contain no live environment, task or RPC reference.

The shell requests code on mount and when its package fingerprint or configuration
changes. Ordinary proof edits, goals, cursor positions and position-specific RPC
session changes update a healthy component without package or asset requests.
The shell uses `buildIRPackage` when code identity changes. It does not poll
or subscribe to document edits. An edit affecting the widget definition
re-elaborates its description. Upstream `getWidgets` supplies
the updated props. Identical package inputs produce the same fingerprint even if
source text or declaration positions change.

Package bytes are emitted on demand in the existing server request task from
exactly the retained inputs. Later declarations or annotations at the display
position do not alter a generated widget's program. Put package-affecting
annotations before `vir_proof_widget`. Missing/stale fingerprints fail explicitly;
they never silently select different code from the cursor snapshot. The browser
also rejects a build response whose entry or fingerprint differs from the request. The response
contains only `entry`, `fingerprint`, and `dataBase64`. Defining-file provenance
remains in the package manifest, including for imported widgets; the requesting
document is not presented as the package source.

The fingerprint covers the emitted IR, native extern signatures, initializer
selection and the full manifest, including interface field names and host binding
metadata. It uses Lean's non-cryptographic hashing as a local change detector,
like native widget module hashes; collisions are possible and it is not an
authenticity check. At acquisition,
the browser also compares the complete package SHA-256 and compiled Wasm module
against the installed runtime to avoid an unnecessary remount. Each acquisition
reads the selected Wasm bytes and reuses compilation by their SHA-256. Relative
paths and file timestamps/sizes are not cache identities. Identical bytes can share
compilation across projects; different bytes at the same path cannot. This costs a
Wasm transfer on actual code acquisition, including recovery attempts, but healthy
proof/context updates still perform no asset requests. Successful compilations
remain cached for the page lifetime, one entry per distinct Wasm content; repeated
Wasm rebuilds can therefore grow the cache. Concurrent acquisitions share
compilation but each reads and hashes its bytes.

The `readAsset` RPC returns only the requested path and base64-encoded bytes.
There is no separate asset-stat request or timestamp, size, MIME, or revision
metadata in this protocol. Rebuild the Lean provider and generated Infoview
JavaScript bundle together when changing this response shape; no legacy metadata
aliases are accepted.

### Publication and recovery

The loader owns each fresh runtime while it runs the component factory.
The shell publishes the result in a React layout effect after checking
the current request and the health of both runtimes.
Until then the old widget can still fail. If a load becomes obsolete before
its factory starts, the loader skips the factory. If the factory is already
running, the loader lets it return before disposing of the unused runtime.
Either way the abandoned component never renders. A refresh that reuses the
displayed runtime borrows it and cannot dispose of it.

| Event | What the shell does |
| --- | --- |
| Suspense hides a load | Keeps the result until reveal or removal. This can hold an unpublished runtime while hidden. Reveal resumes the current request without repeating it. |
| Activity disconnects passive effects | Discards a prepared result or one that arrives while disconnected. Reactivation can repeat that acquisition. |
| Loading or the new factory fails | Shows the error and keeps the last healthy widget for this configuration. A new RPC context permits another attempt. |
| The displayed runtime traps | Shows the original failure and cancels any pending replacement. Reload the panel or change the widget code to start a fresh runtime. |

RPC contexts are position-specific, so cursor movement can supply a fresh
context. If the context changes while a load is pending and the load fails,
the shell tries the newer context once. Updating the loading status does
not rerun session lookup. A broken connection cannot create its own retry loop.

Compilation/fingerprint failures are Lean elaboration diagnostics. No
fingerprint is published for an invalid package; its display/removal follows the
upstream widget registration behavior. A later valid code description can load
normally. In the generated-widget regression, invalid helper elaboration removes
the widget description and UI; repair restores it with a fresh component mount,
even when the fingerprint matches the earlier valid program. Escaped continuations
still retain their original runtime and execute their cleanup guards. There is no
periodic retry or Retry button.

A runtime trap is terminal even if application code catches the exception
or handles a rejected Promise. The shell reads the first failure through
`useSyncExternalStore` before rendering the widget. If a hidden widget fails,
reveal shows the original error without invoking its component again.
An RPC context change alone cannot restart a failed runtime.

Failure notification also invalidates a hidden widget whose host reuses
the same React element. Full deactivation releases the failed runtime even
before reveal. Suspense alone can keep passive effects connected, so disposal
can wait until reveal or removal. While the shell remains mounted, its error
boundary contains cleanup errors attributable to that failure. Mixed
aggregates and unrelated errors still reach the upstream boundary. If React
removes the entire shell, it owns any errors from descendant cleanup,
including a Lean callback that can no longer run. See [the cleanup contract](../reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal).

Fingerprint generation performs package analysis once per elaboration of the
widget command. This can increase definition/build time and compiled module size;
Lean can reuse an unchanged command's elaboration after later proof edits. An
edit that causes the command to re-elaborate runs analysis again, but an unchanged
fingerprint still suppresses browser code requests. Binary emission and transfer
remain deferred until the widget is requested.

Import `Vir.Infoview.Client.Types` or `Vir.Infoview.Panel.Types` for handle
types in native code. These modules share the bundle-free `VirInfoviewCore`
library with `Vir.Infoview.Assets` and `Vir.Infoview.Package`.
`Vir.Infoview.Client` and `Vir.Infoview.Panel` provide the browser bindings
without building the widget shell.

Build the optional widget module with `lake build VirInfoview`. Importing
`Vir.Infoview` or `Vir.Infoview.Widget` acquires the runtime pack for the
selected VIR revision and embeds its `infoviewWidget` JavaScript member.
This Lake build needs no Node installation. For an unpublished revision, set
`VIR_RUNTIME_PACK` to a matching local pack. A local `npm run build:demo`
prepares one at `build/upstream-probe/runtime.virres`.
Restart the Lean server or reopen an already-open example after rebuilding
the module. The bundle imports the host's React modules directly. The root
bindings use `createRoot` from `react-dom/client`. Infoview itself mounts the
widget in its existing tree.

## Sessions and calls

`Infoview.useRpcSession` calls the actual upstream `useRpcSession()` hook and
returns the exact position-specific `RpcSessionAtPos` as `Infoview.RpcSession`.
It obtains its
position from the surrounding infoview context, which may differ from
`PanelWidgetProps.pos`; use each value for the contract that supplied it.

| Lean operation or value | Native behavior |
| --- | --- |
| `RpcSession.call session method params` | `session.call(method, params)` |
| `RpcSession.callWithOptions session method params options` | `session.call(method, params, options)` |
| `Js.Promise Response` | The exact returned Promise |
| `Response` | The exact response graph, including registered server references |

Pass the JavaScript wire value expected by the server as request data.
`ClientRequestOptions.empty` constructs an ordinary empty JavaScript options
object and omits `abortSignal`. `ClientRequestOptions.setAbortSignal` assigns an
`AbortController`'s exact native signal to that object without wrapping either
value or changing cancellation behavior.

### Structured typed replies

For a closed Lean response type, derive a `json-safe-v1` writer on the
server and a decoder in the client. A server RPC can return `Vir.toJsonSafe page`
directly. The Infoview session delivers the parsed JavaScript
value, which `Js.decode?` materializes inside the current `RuntimeM`. Keep
shared protocol types in a pure Lean module without `Vir.Js.*` imports so the
native LSP server compiles cleanly; see
[Data boundaries](DATA_BOUNDARIES.md#sharing-types-across-the-lsp-widget-boundary)
for how wire replies, browser-local `JSL` state, and server `RpcPtr` references
fit together.

```lean
-- Protocol.lean
module
public import Vir.Package.JsonSafe
meta import Vir.Compiler.Interface.JsonSafeDeriving

public structure Preview.Page where
  title : String
  count : Nat
  deriving Vir.ToJsonSafe
```

```lean
-- Client.lean
module
public import Protocol
public import Vir.Js

open Lean.Vir
deriving instance Js.FromJsonSafe for Preview.Page
```

In the fulfillment handler, pass the `Js.Any` reply from
`RpcSession.callWithOptions` to `Js.decode? (α := Preview.Page)`. Check
`Except.error` for a rejected wire value and keep the last rendered page if
appropriate. The error message is for display. RPC rejection, runtime failure,
and callback retirement continue through their existing channels. This
composition keeps request options and cancellation on the ordinary session API.

For a reply with a large hover table, the client can declare its field as
`Js.Lazy (Array HoverInfo)` to defer the entire table, or
`Array (Js.Lazy HoverInfo)` to defer individual entries. Derive
`Js.FromJsonSafe` on the projection and provide an instance for the
type you decode on demand. The server writer still uses its full pure Lean
type. An extension field declared as `Lean.Json` carries a regular JSON subtree.
See [deferred fields](../design/JSON_SAFE_VALUE_CODEC.md#deferred-client-fields).

For a typed prop holding an optional Lean-owned snapshot, declare
`Js.Nullable (JSL Snapshot)` for a null sentinel or
`Js.UndefinedOr (JSL Snapshot)` for undefined. Read it with `toOption`,
then use `LeanRef.fromJSL` on a present value. This requires a prop producer
whose type already establishes the snapshot type. The runtime validates
handle ownership, and the Lean type index is erased.
JSL stores browser-local Lean values; it is not an RPC wire representation.

`call` and `callWithOptions` both accept request data through its
`JsHandleView` instance and return a Promise with the selected response view.
For example,
`Infoview.InteractiveGoals` names the upstream RPC result object, and its
`goals` method reads the exact native array. `PanelWidgetProps.goals` reads
the corresponding array from panel props.

## Promise continuations

Host imports execute synchronously. A native Promise crosses as an exact `Js`
result without awaiting, polling or translating it.

`Js.Promise.thenValue`, `thenPromise`, `thenVoid` and `catchValue` delegate to
native Promise methods over exact `Js.Function1` values. They select
value-return, native-Promise-return and `undefined` subsets of TypeScript's
generic signatures. Native resolution still assimilates thenables recursively;
VIR does not compute `Awaited` or reproduce full overload inference. Rejection
inputs are `Js.Any`; `catchValue` recovery retains the input Promise's result
type. See [Selected Promise Relationships](../reference/BINDING_MODALITIES.md#selected-promise-relationships)
for the checked relationships and their limits.

Convert a Lean closure explicitly with `Js.Function.ofLean` or `ofLeanVoid`.
Native functions, including React state setters passed to `thenVoid`, need no
conversion and acquire no VIR-specific lifetime.

`thenValueWithRejection` and `thenVoidWithRejection` forward both functions to
`promise.then(onFulfilled, onRejected)`. The value form selects a common generic
result type; the void form selects `undefined`. This is not
`then(onFulfilled).catch(onRejected)`: an exception in the fulfillment handler
rejects the chained Promise without invoking the sibling rejection handler.

## Editor notifications

`Infoview.useClientNotificationEffect method callback dependencies` forwards to
the upstream infoview hook. The dependency argument is
`Js.UndefinedOr React.DependencyList`: `Js.UndefinedOr.undefined` produces native
`undefined` (the upstream omitted-argument behavior), while `Js.UndefinedOr.ofJs deps`
passes the exact JavaScript array, including `[]`.
The upstream `EditorContext` owns subscription and cleanup. VIR does not queue,
filter or schedule notifications.

The tutorial listens for `textDocument/didChange`, accepts only notifications
whose document URI equals its `PanelWidgetProps.pos` URI, and increments an
application revision used by its request effect. The URI filter and decision to
rerun RPC are application policy, not behavior imposed by the binding. Other
applications may choose different methods, filters and dependencies while
following React's hook rules. The example passes `undefined` to follow editor
connection replacement too: upstream uses an explicit array exactly as supplied,
without adding the editor identity to it.

The lifecycle hooks expose native file and server state. Include the editor
connection in explicit dependency lists when the connection can change.

| Lean API | Upstream value |
| --- | --- |
| `Infoview.useFileProgressEffect callback deps` | `$/lean/fileProgress` payload with `textDocument.uri`, optional `textDocument.version`, and the native `processing` ranges. |
| `Infoview.FileProgressProcessingInfo.isFatal info` | `true` exactly when the optional kind is `LeanFileProgressKind.FatalError` (`2`). Missing and other kinds are `false`. |
| `Infoview.EditorConnection.useServerStoppedEffect connection callback deps` | `ServerStoppedReason` or `Js.UndefinedOr.undefined` when the host clears the stopped state. Restart File uses this clear notification. |
| `Infoview.EditorConnection.useServerRestartedEffect connection callback deps` | The exact server initialization result from the `serverRestarted` event. |

The hooks preserve the upstream event and notification objects. VIR does not
filter them by URI or decide how document ownership reacts to progress, fatal
errors, edits, stops or restarts. `FileProgressParams.processing` entries expose
their full LSP range and optional kind. `Infoview.InteractiveTermGoal.range`
also returns its optional native range. Both are accepted by
`Infoview.EditorConnection.revealLocation connection uri range`, which calls
the native editor's `revealLocation({ uri, range })` and returns its Promise
unchanged. This retains the selection range that `revealPosition` cannot
represent.

## Server references and response types

Keep responses containing server references as exact JavaScript graphs. The
official RPC client registers the reference objects it receives; copying a token
into a Lean record or JSON string would not keep that registered object alive.

```text
Response → externref root → exact response → exact nested RpcPtr objects
```

Property access must preserve the exact nested reference. Passive fields can be
copied explicitly into a Lean snapshot, provided any server reference remains
rooted through its original JS object. Reference resolution uses the server's
`Server.WithRpcRef` protocol, not a VIR resolver or retention store.

A phantom response type describes an expected wire shape; it does not validate
a reply. Shared server/client declarations, runtime checks and decoding are
separate choices. `Js.Object.get` returns `Js.Any`; the tutorial's message
reader applies `Js.String.fromAny`, rejecting malformed fields without coercion.
Its reference reader returns the exact value. Neither is validation of the
whole response schema. See [Lean boundary types](../reference/HOST_BINDINGS.md#lean-boundary-types).

## Cancellation and UI cleanup

Cancellation does not guarantee rejection or prevent an already-completed
response from arriving. Guard publication against obsolete requests independently
of aborting them, as the tutorial's effect does with its `active` flag.
Aborting also does not remove attached Promise handlers.

Normal infoview UI unmount leaves retained Lean continuations callable in their
original runtime, so they can run application stale guards. Explicit runtime
disposal instead rejects a later callback invocation before its Lean body runs.
For the complete cleanup, replacement and failure rules, see
[UI cleanup versus runtime disposal](../reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal).

React purity, hook ordering, effect dependencies and request policy remain
programmer responsibilities, just as in TypeScript. VIR supplies neither a
request scheduler nor additional Lean proofs of these rules.

## Optional serialized HTML

Upstream `mk_rpc_widget%` calls a server method returning serialized
`ProofWidgets.Html` and renders it with `HtmlDisplay`. It is an optional
server-rendered authoring path, not the definition of a ProofWidgets component.
Its serialized component nodes carry a component identifier/export, encoded
props and children.

VIR's similarly named `Lean.Vir.ProofWidgets.Html` is a native
`ReactM React.Node` action, not that wire datatype. For upstream wire
compatibility, pass the existing upstream value to upstream `HtmlDisplay`.
The [component coverage](#component-coverage-and-gaps) below distinguishes
interoperability from a Lean implementation of the same component.

## Current authoring coverage

The tutorial is an all-Lean async application: its Lean effect owns Promise
continuations, abort setup, stale-result suppression, request status and child
state. It uses genuine `Server.WithRpcRef` values and contains a same-position
edit policy, but it is not full ProofWidgets component parity. The goal demo
uses upstream `TaggedText_stripTags` to project `CodeWithInfos` to plain text;
it does not claim parity with upstream interactive-code components or an
elaborator-owned expression/context viewer.

The real-server shell test separately exercises Lean continuations after UI
cleanup and hard disposal. Neither test proves GC timing or arbitrary response
schemas. The [harness guide](../HARNESS.md#infoview-rpc-and-lifetime-checks) distinguishes
these tests from standalone lifetime and upstream async-hook probes.

### Component coverage and gaps

Upstream `Component Props` names a React export in a widget module; its props
cross through `RpcEncodable`. The static
HTML/JSX fixtures and VIR goals/hypotheses panel establish native authoring;
they do not establish completed ports of these upstream components:

| Target | Behavior still to validate in a Lean-authored port |
| --- | --- |
| `InteractiveExpr` | Genuine elaborator-owned `ExprWithCtx`, tagged pretty-printing RPC and upstream `InteractiveCode`; a string goal snapshot is insufficient. |
| `HtmlDisplay` | The existing serialized Html format, component exports, props/children and upstream module resolution. Using upstream HtmlDisplay directly is interoperability, not a completed Lean port. |
| `MakeEditLink` | The supplied editor edit/selection and native child/event behavior. |
| `GoalTypePanel` / `SelectionPanel` | Interactive-code rendering, goal locations and selected-expression behavior; raw panel props retain `selectedLocations`, but VIR has no typed getter yet. |
| `FilterDetails` / `Maximizable` / `InteractiveSvg` | Stateful filtering/layout, SVG events and server updates. |

### Pinned upstream hook limitations

The [manual Chromium probe](../../tests/infoview/upstream-async-probe.mjs) runs
the published hooks unchanged against React. With `@leanprover/infoview` 0.13.0:

- Strict Mode effect replay aborts the initial request without replacement in
  both `useAsync` and `useAsyncPersistent`.
- A cancelled request's late success can enter `useAsyncPersistent`'s cache
  and appear when the next request starts; `useAsync` has no such cache.
- The persistent hook drops the previous value on rejection, unlike the
  tutorial's UI policy.

These observations are specific to the published upstream hooks, not VIR's
Promise bindings. [HARNESS.md](../HARNESS.md#upstream-async-hook-probe) gives the
reproduction command and prerequisites.

## Upstream reference points

The compatibility reference is ProofWidgets4
[`a8acbfd`](https://github.com/leanprover-community/ProofWidgets4/tree/a8acbfd87375ff4abe14ce09db5b7664d383bc7f)
(`ProofWidgets/Component/Basic.lean`, `ProofWidgets/Component/OfRpcMethod.lean`,
`widget/src/ofRpcMethod.tsx`)
and vscode-lean4
[`5a25e6a`](https://github.com/leanprover/vscode-lean4/tree/5a25e6abb2e973b4c89a053acc74c479c0bb2e9f)
(`lean4-infoview/src/infoview/rpcSessions.tsx`,
`lean4-infoview-api/src/rpcSessions.ts`). Browser tests use the published
`@leanprover/infoview-api` version pinned in `package-lock.json`, with the pinned
Lean server and official React.
