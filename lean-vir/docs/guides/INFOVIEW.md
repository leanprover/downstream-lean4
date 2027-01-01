# Experimental Infoview widgets and RPC

Editor widgets, ProofWidgets, and RPC integration are experimental and outside
VIR's official [support scope](../SUPPORT.md) and
[application workflow](APPLICATION_SETUP.md). Unlike static application builds,
editor widgets retain live editor inputs without rebuilding a saved bundle.

Use [React](REACT.md) for component authoring, the
[RPC tutorial](../../examples/tutorials/RpcReferenceWidget.md) for a minimal
client + `@[server_rpc_method]` widget, and the
[Native Infoview example](../../examples/VirNativeInfoview/README.md) for a
larger interactive-goals panel port. Lifetime rules live in
[HOST_BINDINGS.md](../reference/HOST_BINDINGS.md); validation commands live in
[HARNESS.md](../HARNESS.md#infoview-rpc-and-lifetime-checks).

## Widget activation

**Host requirement:** Use a React 19 Infoview host (such as vscode-lean4
extension `0.0.246+`) that maps `react`, `react-dom`, `react-dom/client`, and
`@leanprover/infoview`. Older extensions (such as `0.0.244`) lack the
`react-dom/client` mapping and fail to load the widget module.

In a Lean module with VIR as a Lake dependency, write a component factory
and register it in its own namespace. Use a published revision with a matching
runtime pack. Lake acquires the pack, so the application needs no JavaScript
file, npm install or Wasm copy.

```lean
module
public import Vir.Infoview

public section
open Lean.Vir Lean.Vir.React Lean.Vir.Infoview

namespace MyWidget

def View : RuntimeM (FunctionComponent PanelWidgetProps) :=
  FunctionComponent.ofLean fun _ => do Node.text (← JsValue.ofString "Hello")

vir_proof_widget View
end MyWidget

show_panel_widgets [local MyWidget.widget]
```

[ReactProofWidgetHello.lean](../../examples/tutorials/ReactProofWidgetHello.lean)
uses the same pattern to display the first goal.

If your widget uses a view from another module, add a plain `meta import`
alongside the ordinary import in the file that declares `vir_proof_widget`.

```lean
public import MyApp.View
meta import MyApp.View
```

This lets Lake [refresh the embedded program](#package-identity-and-live-editing)
when a private helper changes. Repeat the pair for each independent application
entry point. You can leave the individual helpers out of the import list.

[`vir_proof_widget`](../../Vir/Infoview/Widget.lean) generates `createComponent`,
`irPackage` (the factory entry and fingerprint), `widgetProps` and `widget`.
Reserve those names in the namespace. If you already declare a custom
`@[widget_module] def widget` there, rename it and update its activations.
The generated module imports the shared shell by hash and supplies the package
identity. Its source changes with the fingerprint, so the editor may remount
the panel after a code change. Use
[`embeddedWidget`](#keeping-a-custom-panel-mounted) when the shell must keep
its identity across factory changes.
For each package generation, the shell creates a fresh runtime with its own
browser bindings, invokes `irPackage.entry`, and renders the returned component
inside the Infoview tree so all surrounding React contexts are inherited
directly. `PanelWidgetProps` crosses as a native object (nested fields preserve
identity; top-level object identity is not promised across renders). Prop
updates reuse the component; configuration or package-byte changes remount it.

### Building `VirInfoview`

- Import `Vir.Infoview.Client.Types` or `Vir.Infoview.Panel.Types` for
  bundle-free handle types owned by `VirInfoviewCore`.
- `Vir.Infoview.Assets` and `Vir.Infoview.Package` provide the
  [native server helpers](NATIVE_CLIENTS.md) without a runtime pack. Import
  just `Assets` to avoid building the compiler.
- `Vir.Infoview.Client` and `Vir.Infoview.Panel` provide the browser bindings
  without building the widget shell.
- `Vir.Infoview` provides the widget shell and the embedded runtime RPC.
  Use `Vir.Infoview.Widget` alone for a shell with an explicit Wasm path.
  Both imports acquire the matching pack and embed its `infoviewWidget` JS
  bundle without Node. `Vir.Infoview.Runtime` alone supplies the RPC without
  the shell. If you used that import for widgets, switch to `Vir.Infoview`.

  Inside `lean-vir`, build with `lake build VirInfoview` (for an unpublished
  revision, set `VIR_RUNTIME_PACK=build/upstream-probe/runtime.virres` after
  `npm run build:demo`). Restart the Lean server or reopen open files after
  rebuilding.

### Serving Wasm from the runtime pack

`Vir.Infoview` includes `Vir.Infoview.Runtime`, which registers
`Lean.Vir.Infoview.readRuntime`. During the build, Lean validates the selected
pack and embeds its content ID, descriptor JSON and Base64 Wasm in a separate
data module. Each file worker parses the descriptor on first use and shares the
response across sessions. Changing the selected pack rebuilds the data module.

For access to the complete bundle, import `Vir.Resources.Runtime` explicitly.
Import `Vir.Resources.Members` for bundle projections. Applications that need
both the complete bundle and the RPC embed both representations.

The generated `MyWidget.widgetProps` leaves `wasmPath` empty.
Existing activations with the shared shell and those props also use the RPC.

For a project-relative Wasm file from the same build, pass explicit props to
the shared shell. This also supports projects that import only
`Vir.Infoview.Widget` to omit the embedded Wasm response.

```lean
def projectProps : Lean.Vir.Infoview.WidgetProps :=
  { MyWidget.widgetProps with wasmPath := "web/public/vir-upstream.wasm" }

show_panel_widgets [local Lean.Vir.Infoview.widget with projectProps]
```

A nonempty path uses `readAsset`. An omitted path or `""` selects
`readRuntime`. The shell never falls back between sources. If the runtime RPC
is missing, import `Vir.Infoview` and restart the Lean server.

### Keeping a custom panel mounted

Use `Lean.Vir.Infoview.embeddedWidget` with dynamic props when the panel owns
document state that should survive program edits. Import `Vir.Infoview` for
the embedded runtime RPC. For a panel without custom JS, write

```lean
show_panel_widgets [local Lean.Vir.Infoview.embeddedWidget with MyWidget.widgetProps]
```

For a custom React owner, mark `__VIR_SHELL__` as external in the bundler.
Resolve it once in the owner's module, independently of the current program.

```lean
@[widget_module]
def preview : Lean.Widget.Module where
  javascript := (include_str "preview.js").replace "__VIR_SHELL__"
    s!"widget_module:hash,{Lean.Vir.Infoview.embeddedWidget.javascriptHash.val}"

show_panel_widgets [local preview with MyWidget.widgetProps]
```

The default component forwards the current props, including native values
such as a React component supplied by the owner. Leave `runtimeContentId`
out of your props. The wrapper reserves that name and takes the pack ID from
the same validated input as the shell. Its module hash stays stable across
program edits and changes when the pack rotates.

A nonempty `wasmPath` still requests a project asset. If a separate worker
needs that path, keep it in the owner and pass `wasmPath: ""` to the panel
to use the embedded runtime. Use `Lean.Vir.Infoview.widget` for unpinned reads
or the named loader exports below.

#### Tracking JavaScript changes in Lake

`include_str` reads a file relative to the Lean source. Lake can reuse the old
compiled module when only that file changes. Declare the JavaScript file as
an input to the library that embeds it. For example, with `Preview.lean` and
`preview.js` at the package root, use this in `lakefile.lean`.

```lean
input_file previewJs where
  path := "preview.js"

lean_lib Preview where
  needs := #[previewJs]
```

The `input_file` path is relative to the package root. If a Lake target
generates the bundle, put that target in the library's `needs` instead.

### Opening other programs from a custom widget module

Use the loader shipped with the widget to open a program outside the displayed
widget. Get `expectedRuntimeContentId` from your build, independently of the
RPC reply. For a project file, your build must also supply the matching runtime
manifest.

```js
import VirInfoviewWidget, {
  acquireRuntimeWasm,
  prepareRuntime,
} from "__VIR_WIDGET__";

async function openRuntime(rpcSession, props, build, signal) {
  const { expectedRuntimeContentId } = build;
  const { wasmBytes, runtimeManifest } = await acquireRuntimeWasm({
    rpcSession,
    signal,
    ...(props.wasmPath ? { wasmPath: props.wasmPath } : { expectedRuntimeContentId }),
  });
  return prepareRuntime({
    wasmBytes,
    runtimeManifest: runtimeManifest ?? build.runtimeManifest,
    expectedRuntimeContentId,
    signal,
  });
}
```

- **Embedded runtime** (omitted or empty `wasmPath`). The helper checks the
  envelope, compatibility and Wasm payload. Supply `expectedRuntimeContentId`
  to require a specific pack (64 lowercase hexadecimal digits). Without a pin
  the Lean server selects the pack. The result has `source: "runtime"`,
  `runtimeManifest` containing `contentId` and `descriptor`, and convenience
  fields `contentId` and `compatibility`. Its `wasmPath` is `null`.
- **Project asset** (nonempty `wasmPath`). The helper checks the returned
  path and decodes the bytes. The result has `source: "asset"` and the path.
  Its `runtimeManifest`, `contentId` and `compatibility` are `null`. The RPC
  supplies no inventory to verify against, so pass the expected ID only to
  `prepareRuntime`, which verifies the bytes against your build's manifest.
- **Ownership and reuse.** Both results include `wasmSha256` and a standalone
  `wasmBytes` Uint8Array. Transferring its buffer to a worker detaches only
  that caller's bytes. Concurrent reads with the same RPC session and the same
  explicit content ID share one request. Unpinned and asset reads always start
  fresh, including during a refresh. The helper retains no completed bytes.
  Keep a prepared runtime to open several programs.
- **Cancellation and retries.** Each caller sets its own deadline by passing
  an `AbortSignal`, for example `AbortSignal.timeout(10_000)` for ten seconds.
  Cancellation rejects that caller with `AbortError`. A retry with a fresh
  signal, the same session and the same pin rejoins the pending request if
  another caller is still waiting. When the last caller cancels, the helper
  signals the transport and the next retry starts a new request immediately.
  A caller that omits the signal can keep a stalled request open indefinitely.

Mark `__VIR_WIDGET__` as external in your bundler and
[track `widget.js` in Lake](#tracking-javascript-changes-in-lake).
Let Lean fill in the module that the Infoview already loads.

```lean
@[widget_module]
def widget : Lean.Widget.Module where
  javascript := (include_str "widget.js").replace "__VIR_WIDGET__"
    s!"widget_module:hash,{Lean.Vir.Infoview.widget.javascriptHash.val}"
```

`prepareRuntime` is the SDK function described in
[Owned programs from in-memory bytes](../reference/RESOURCE_LIFETIME.md#owned-programs-from-in-memory-bytes),
with the same checks, cancellation and host defaults. Dispose each program
you create independently of the displayed widget. A worker can reuse the
compiled module by adopting a
[shared snapshot](../reference/RESOURCE_LIFETIME.md#share-verified-runtime-preparation-with-workers)
with its own expected runtime content ID.
The module also exports `LeanError`, `LeanArgumentError` and
`ProgramCreationError`. A Web Worker cannot import widget modules, so its script
still needs its own copy of the SDK. Treat other named exports as internal.

### Keep a preview visible while editing the same file

The current Infoview follows the cursor. Moving above `show_panel_widgets`
leaves the region where the widget is active. Pin a position inside that
region to keep a live preview next to the current goals.

1. Open [ReactProofWidgetHello.lean](../../examples/tutorials/ReactProofWidgetHello.lean)
   in VS Code. Put the cursor on `intro h` below `show_panel_widgets`.
2. Run **Lean 4: InfoView: Toggle Pin** from the Command Palette.
3. Move up to `View` and change `Hello from` in the heading. The pinned
   preview updates when Lean rechecks the file, even before you save.
   Undo the edit to see the original heading again.

The extension pins a source position. Moving the cursor alone keeps the
pinned widget mounted. Changing its implementation can remount the component
and reset local React state. If you remove the activation or the file no
longer elaborates at the pin, the widget may disappear.

### Package identity and live editing

`vir_proof_widget` analyzes its factory and closure once at elaboration time,
storing a fingerprint and the analyzed IR, initializers, and manifest in Lean's
environment extension (carried in compiled `.olean`/`.ir` data for imported
widgets, with no live environment, task, or RPC references).

The [plain `meta import` above](#widget-activation) tells Lake to track
transitive implementations even when the public API stays the same.
On Lean 4.37.1, `meta import all MyApp.View` can load the same code during
elaboration but miss a private helper edit on the next `lake build`.

Put package-affecting annotations **before** `vir_proof_widget`. Later
declarations never alter the retained program. Ordinary proof edits, cursor
moves and position-specific RPC session changes update a healthy widget
without fetching a package or runtime.

The shell uses three identities to decide what work to repeat.

| Identity | What it identifies | When the shell uses it |
|---|---|---|
| Program fingerprint | Lean's non-cryptographic hash of the IR, extern signatures, initializers and manifest | A changed fingerprint requests a fresh program. The shell checks the entry and fingerprint returned by `buildIRPackage`. |
| Runtime pack content ID | The validated pack that supplied the generated widget's shell | The shell remembers the last ID it verified and compiled. A match skips `readRuntime` across edits and RPC sessions, even after a worker restart. |
| Wasm SHA-256 | The exact Wasm bytes | The shell reuses compiled code for equal bytes, including across different packs. Distinct Wasm builds grow this cache for the lifetime of the loaded shell. |

For example, editing a heading can change the program fingerprint while the
pack ID stays the same. Changing only the pack descriptor requires a fresh
verified runtime response, but identical Wasm bytes can reuse the compiled
module. Within the same widget configuration, the shell compares the full
package SHA-256 and compiled module identity before replacing a healthy
component. Each changed program gets fresh runtime state and browser bindings.

Direct activations of `Lean.Vir.Infoview.widget` with `widgetProps` and all
explicit file paths read from the server on each acquisition. `readAsset`
returns the path and Base64 bytes only. Paths and timestamps never identify
compiled code.
Calling `acquireRuntimeWasm` explicitly still retrieves independently
transferable bytes even when the shell already has the compiled module.
Rebuild the Lean provider and generated Infoview JS together on protocol changes.

Meta tooling that prepares a live widget directly can call
`prepareWidgetPackage` for typed admission diagnostics. Its failure
contains the existing Markdown `report` and an array of blockers such as a
non-module snapshot, missing IR declaration, unresolved native extern,
unsupported initializer, or package diagnostic. Use the blocker constructors
for decisions and the report for human-facing details.

### Publication and recovery

The loader owns each fresh runtime while running the factory and publishes it in
a React layout effect only if the request is still current and both runtimes are
healthy; abandoned components never render. A refresh reusing the displayed
runtime borrows it and never disposes it.

| Event | Shell behavior |
| --- | --- |
| Suspense hides a load | Keeps the prepared result (and unpublished runtime) until reveal or removal; reveal resumes without repeating the request. |
| `Activity` disconnects passive effects | Discards prepared or in-flight results; reactivation can re-acquire. |
| Load or factory fails | Shows the error and keeps the last healthy widget for this configuration; a newer RPC context permits one retry. |
| Displayed runtime traps | **Terminal:** shows the original failure (checked via `useSyncExternalStore` before rendering) and cancels pending replacements. An RPC context change alone cannot restart it—reload the panel or change widget code. |

Elaboration/fingerprint errors surface as Lean diagnostics and remove the widget
until repaired. Failure invalidates hidden widgets too (`Activity` deactivation
disposes immediately; `Suspense` may wait until reveal or removal). While
mounted, the shell error boundary contains cleanup errors attributable to that
failure; unrelated/mixed aggregates and full shell unmount errors propagate to
React. See [UI cleanup versus runtime disposal](../reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal).

## Sessions and calls

`Infoview.useRpcSession` calls upstream `useRpcSession()` and returns the
position-specific `Infoview.RpcSession` (its context position may differ from
`PanelWidgetProps.pos`).

- `RpcSession.call session method params` and
  `RpcSession.callWithOptions session method params options` invoke the native
  methods and return `Js.Promise Response` with exact JS values.
- Build options with `Infoview.ClientRequestOptions.empty` (omits `abortSignal`)
  and `ClientRequestOptions.setAbortSignal` (assigns the exact native
  `AbortSignal`).

### Structured typed replies

For closed Lean response types, keep shared types in a native-safe `Protocol`
module (`deriving Vir.ToJsonSafe`), return `Vir.toJsonSafe value` from
`@[server_rpc_method]`, and decode `Js.Any` replies in the browser widget with
`deriving instance Js.FromJsonSafe for T` + `Js.decode?` (handling
`Except.error` for wire mismatches):

```lean
-- Protocol.lean (native-safe: no Vir.Js.* imports)
module
public import Vir.Package.JsonSafe
meta import Vir.Compiler.Interface.JsonSafeDeriving

public structure Preview.Page where
  title : String
  count : Nat
  deriving Vir.ToJsonSafe
```

```lean
-- Client.lean (browser widget)
module
public import Protocol
public import Vir.Js

open Lean.Vir
deriving instance Js.FromJsonSafe for Preview.Page
```

- Use `Js.Lazy α` / `Array (Js.Lazy α)` on a client projection to defer decoding
  large subtrees, and `Lean.Json` fields for application-defined JSON subtrees
  ([deferred client fields](JSON_SAFE_CODECS.md#deferred-client-fields)).
- Use `Js.Nullable (JSL Snapshot)` or `Js.UndefinedOr (JSL Snapshot)` for
  browser-local typed props (`JSL` is never an RPC wire format).
- See [Data boundaries](DATA_BOUNDARIES.md#sharing-types-across-the-lsp-widget-boundary)
  for the full 3-layer `Protocol`/`Server`/`Client` split.

## Promise continuations

Host calls are synchronous. Promises cross unawaited as `Js.Promise α`.
See [native promises](LEAN_VIR_LIBRARY.md#native-promises) for Lean callbacks,
native functions and result types. In a widget, use the effect's signal to
[guard reply and recovery callbacks](REACT.md#cancellation).

## Editor notifications

`Infoview.useClientNotificationEffect method callback deps` forwards directly to
the upstream hook (`EditorContext` owns subscription; VIR does not queue or
filter). Its `deps : Js.UndefinedOr React.DependencyList` preserves the
distinction between `undefined` (re-subscribes on render, tracking editor
connection replacement) and an explicit array such as `[]` (**must explicitly
include the editor connection** when it can change). See
[hook dependencies](REACT.md#hook-dependencies) for the Lean arguments.

**Keyed replacement and notification lifetime:** Replacing a mounted widget by
changing its React key or runtime generation resets page hooks and tears down
notification subscriptions. If edit notifications during replacement matter,
observe edits above the shell, pass current document facts via native props,
reacquire state on host remount, and keep sessions, callbacks, and `JSL`
handles local to one generation.

| Lean API | Upstream value |
| --- | --- |
| `Infoview.useFileProgressEffect callback deps` | `$/lean/fileProgress` payload (`textDocument.uri`, optional `version`, native `processing` ranges). |
| `Infoview.FileProgressProcessingInfo.isFatal info` | `true` iff optional kind is `LeanFileProgressKind.FatalError` (`2`). |
| `Infoview.EditorConnection.useServerStoppedEffect conn callback deps` | `ServerStoppedReason` or `undefined` when cleared (e.g. Restart File). |
| `Infoview.EditorConnection.useServerRestartedEffect conn callback deps` | Exact `serverRestarted` initialization result. |
| `Infoview.EditorConnection.revealLocation conn uri range` | Calls `revealLocation({ uri, range })` with native LSP ranges (`processing` returns `EditorRange`; `InteractiveTermGoal.range` returns `Js.UndefinedOr Infoview.EditorRange`). |

## Server references and response types

Keep responses containing `Server.WithRpcRef` (`RpcPtr`) as exact JS object
graphs—`@leanprover/infoview`'s RPC client tracks liveness by the registered JS
object identity, so copying tokens into a Lean record or JSON string breaks
liveness. Passive fields may be projected into Lean as long as server references
stay rooted in their original JS objects.

Phantom response types do not validate untrusted replies; narrow untyped fields
explicitly (e.g. `Js.Object.get` + `Js.String.fromAny`) or use `Js.decode?`.

## Cancellation and UI cleanup

Aborting a request can still leave a Promise handler queued. In
[RpcReferenceWidget.lean](../../examples/tutorials/RpcReferenceWidget.lean),
`Hooks.useEffect` gives each setup a fresh signal. The widget passes it to
the request. [InfoviewRequest.handleReply](../../examples/InfoviewRequest.lean)
guards the reply with `signal.unlessAborted` and uses `DomM.onRejected` for
both request failures and exceptions from the reply handler.
A pure state updater checks the immutable request key again before publishing
a result. See [React cancellation](REACT.md#cancellation).

Normal Infoview UI unmount runs React cleanup while keeping the VIR runtime
alive (so surviving callbacks still run stale guards); explicit runtime disposal
rejects entry before Lean runs
([UI cleanup versus runtime disposal](../reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal)).

## Optional serialized HTML

Upstream `mk_rpc_widget%` renders serialized `ProofWidgets.Html` via upstream
`HtmlDisplay`. VIR's `Lean.Vir.ProofWidgets.Html` is a native `ReactM Node`
action, not that wire type; for wire compatibility, pass upstream serialized
values directly to upstream `HtmlDisplay`.

## Coverage and remaining gaps

- [RpcReferenceWidget.lean](../../examples/tutorials/RpcReferenceWidget.lean)
  demonstrates all-Lean async RPC with genuine `Server.WithRpcRef`, cancellation,
  and same-position edits.
- [ReactProofWidgetHello.lean](../../examples/tutorials/ReactProofWidgetHello.lean)
  is a minimal hello demo projecting `CodeWithInfos` to plain text via
  `CodeWithInfos.stripTags`.
- [examples/VirNativeInfoview](../../examples/VirNativeInfoview/README.md) is a
  richer Lean port that traverses tagged `CodeWithInfos`, calls
  `Lean.Widget.InteractiveDiagnostics.infoToInteractive`, renders interactive
  type popups and `InteractiveTermGoal`, and handles clipboard feedback.

Remaining gaps relative to full upstream ProofWidgets / Infoview parity:

| Target | Remaining gaps |
| --- | --- |
| `InteractiveExpr` / `GoalTypePanel` / `SelectionPanel` | Expression selection, typed `selectedLocations` getter on panel props, modifier-click navigation, and Markdown/math rendering in doc popups. |
| `HtmlDisplay` | Native Lean port of the serialized `ProofWidgets.Html` format and upstream module resolution (using upstream `HtmlDisplay` directly is interop only). |
| `MakeEditLink` | Editor edit/selection behavior and native child/event wrapper. |
| `FilterDetails` / `Maximizable` / `InteractiveSvg` | Stateful filtering/layout, SVG events, and server updates. |

### Pinned upstream hook limitations

In `@leanprover/infoview` `0.13.0` (verified by
[upstream-async-probe.mjs](../../tests/infoview/upstream-async-probe.mjs); see
[HARNESS.md](../HARNESS.md#upstream-async-hook-probe)): Strict Mode replay
aborts the initial request in both `useAsync` and `useAsyncPersistent`, a
cancelled request's late success can populate `useAsyncPersistent`'s cache, and
`useAsyncPersistent` drops the previous value on rejection. These are upstream
hook behaviors, not VIR Promise-binding bugs.

Compatibility reference commits: ProofWidgets4
[`a8acbfd`](https://github.com/leanprover-community/ProofWidgets4/tree/a8acbfd87375ff4abe14ce09db5b7664d383bc7f)
and vscode-lean4
[`5a25e6a`](https://github.com/leanprover/vscode-lean4/tree/5a25e6abb2e973b4c89a053acc74c479c0bb2e9f).
