# A native RPC response in a Lean React component

[RpcReferenceWidget.lean](RpcReferenceWidget.lean) is an all-Lean infoview
application. It owns the request effect, native Promise continuations,
cancellation, stale-result guard, loading/error state and rendered child state.
There is no application JavaScript companion.

`WidgetView` is a `RuntimeM (React.FunctionComponent
Infoview.PanelWidgetProps)` factory. React supplies the native panel props
directly; the component calls the actual `Infoview.useRpcSession` hook for its
position-specific session, whose context position can differ from `props.pos`.
It uses `props.pos` only for its edit-notification URI filter. `vir_proof_widget
WidgetView` generates `createComponent`, `irPackage` and `widgetProps`; the
factory is the only package root. In this repository, a file importing both
`tutorials.RpcReferenceWidget` and the native server fixture
`fixtures.infoview.RpcBrowserServer` can activate it with:

```lean
show_panel_widgets [local Lean.Vir.Infoview.widget with
  RpcReferenceWidget.widgetProps]
```

The executable server side remains
[RpcBrowserServer.lean](../../fixtures/infoview/RpcBrowserServer.lean). Its
`create` method returns a message and a genuine `Server.WithRpcRef`; `read`
accepts that exact registered reference back. Its cancellation-only and goal
snapshot methods are acceptance fixtures, not public VIR APIs.

## Request lifetime

The effect constructs an ordinary JavaScript options object with
`Infoview.ClientRequestOptions.empty`, then
`ClientRequestOptions.setAbortSignal` assigns the exact native
effect-owned `AbortSignal` to `options.abortSignal`. Neither operation wraps the
options or signal, and the empty object omits `abortSignal` rather than using
`null`.

`Hooks.useEffect` receives the ordinary setup function returned by
`Browser.AbortSignal.setup`. Each passive setup gets a fresh controller.
Its native cleanup aborts once, even if Lean can no longer run. Setup failure
also attempts cleanup. Rendering acquires no request resources.

The [shared example helper](../InfoviewRequest.lean) guards each direct Lean
callback with `Js.Function.unlessAborted` and returns the native Promise chain.
The second step handles both request rejection and exceptions thrown by the
first step. A transport may still deliver a late success. The native guard
checks for abort or terminal runtime failure before entering Lean.

React may commit new inputs before it cleans up the previous passive effect.
The widget memoizes a request key for the session, query, URI and revision.
A different key starts a loading state while preserving the previous reply.
Discarding the memo can cause an extra request, which is safe. A callback
rechecks the signal after foreign code can reenter React. Its state updater
compares immutable keys, so React can defer or replay it without consulting
a mutable signal. An abandoned render leaves the committed request active.
The last successful response remains visible while a replacement request
loads or fails. A generic message covers rejections of any type.

The response stays an exact JavaScript graph. `reference` projects the original
nested server reference and `readReference` sends that value back to its owning
session. Copying a token into a Lean record or JSON value would not preserve the
RPC client's reference lifetime. `message` checks only that one field is a
primitive string; it does not validate the complete reply schema. JSX embeds
`Node.text label` directly, so this string is not decoded into Lean and encoded
again for display. With `open scoped Lean.Vir.Js`, `js#"message"` abbreviates
the effectful `JsValue.ofString "message"` construction for literal keys.

## Same-position edits

`Infoview.useClientNotificationEffect` forwards the method, callback and optional
dependency list to the upstream infoview hook. Native `undefined` and an empty
JavaScript array remain distinct, expressed by `Js.UndefinedOr`, not `Option`.
The tutorial subscribes to `textDocument/didChange`, filters notifications to
the URI projected from native `PanelWidgetProps.pos`, and increments a revision
included in the request effect's dependencies. Filtering by URI and choosing to
refresh are application policy; VIR does not queue, filter or schedule
notifications. This example passes `undefined` so the subscription follows the
current editor connection on every render as well as changes to the URI. This
subscribes/unsubscribes every render; the upstream hook does not await those
operations, and VIR adds no ordering. An explicit dependency list must account
for context changes.

The component function and request object remain stable across unrelated shell
renders. A matching edit starts another request at the same position without
replacing the child component, so its local counter is retained. A new session,
query identity or revision reruns the effect under the same stale-publication
rules.

## Cleanup

Normal infoview unmount runs React effect cleanup and removes the upstream
notification subscription, but it does not hard-dispose the VIR runtime.
Surviving callbacks therefore remain callable in their original generation and
must obey the application's stale guard.

Promise continuations remain attached, but after native retirement the guarded
ones return undefined without entering Lean, even after disposal or a fatal
runtime failure. Active callback errors still propagate through the existing
Promise chain. The guard checks for synchronous runtime failure too, so it skips
callbacks queued ahead of the failure notification microtask. Ordinary native cleanup and owned-host disposal can abort without
interpreter entry.
See the [runtime disposal contract](../../docs/reference/HOST_BINDINGS.md#lean-backed-javascript-values).

For the real-server browser check and prerequisites, see
[Infoview RPC and lifetime checks](../../docs/HARNESS.md#infoview-rpc-and-lifetime-checks).
