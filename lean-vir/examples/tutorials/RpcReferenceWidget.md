# A native RPC response in a Lean React component

*Experimental* ([support scope](../../docs/SUPPORT.md),
[Infoview guide](../../docs/guides/INFOVIEW.md)).

[RpcReferenceWidget.lean](RpcReferenceWidget.lean) is an all-Lean Infoview
widget with no companion JavaScript file. It owns the request effect, native
Promise continuations, cancellation, stale-result guard, loading/error state,
and rendered child state.

`WidgetView` has type `RuntimeM (React.FunctionComponent
Infoview.PanelWidgetProps)`. React passes native panel props directly, while
`Infoview.useRpcSession` obtains the position-specific session from context
(its position may differ from `props.pos`, which the widget uses only to filter
edit notifications by URI). `vir_proof_widget WidgetView` generates
`createComponent`, `irPackage`, and `widgetProps`. Activate it against the
server fixture [RpcBrowserServer.lean](../../fixtures/infoview/RpcBrowserServer.lean)
with:

```lean
show_panel_widgets [local Lean.Vir.Infoview.widget with
  RpcReferenceWidget.widgetProps]
```

`RpcBrowserServer.lean` exposes `create` (returning a message plus a genuine
`Server.WithRpcRef`) and `read` (accepting that exact registered reference back).

## Request lifetime and stale guards

1. **Options & abort signal:** Build options with
   `Infoview.ClientRequestOptions.empty` (omits `abortSignal`) and
   `ClientRequestOptions.setAbortSignal`, passing the native `AbortSignal`
   created by [`EffectCallback.ofLean`](../../docs/guides/REACT.md#effect-cleanup).
   Replacement, unmount, setup failure or provider disposal aborts the signal
   once without entering Lean.
2. **Guarded Promise chain:** [InfoviewRequest.lean](../InfoviewRequest.lean)
   wraps each direct Lean callback with `Js.Function.unlessAborted` and chains a
   two-step `thenVoid` / `thenVoidWithRejection` so rejections and `onReply`
   errors both reach `onError` (see [React cancellation](../../docs/guides/REACT.md#cancellation)).
3. **Immutable request key:** Because React can commit new props before passive
   cleanup runs, the widget memoizes a fresh JS object key per
   `(session, query, URI, revision)` and compares keys with `Js.strictEqual`
   inside pure state updaters. The last successful reply remains visible while a
   replacement loads or fails; callbacks recheck the signal after calls that can
   reenter React.
4. **Server reference preservation:** The reply stays an exact JS graph.
   `reference` projects the nested `RpcPtr` and sends it unchanged back to its
   session (copying tokens into Lean records or JSON breaks RPC client
   liveness). `message` narrows one string field with `Js.String.fromAny` and
   renders it directly via `Node.text` without Lean decoding.

## Same-position edits

`Infoview.useClientNotificationEffect` subscribes to `textDocument/didChange`,
filters by `PanelWidgetProps.pos` URI, and increments a revision in the request
effect's dependencies. Passing `Js.UndefinedOr.undefined` (distinct from `[]`)
lets the subscription follow editor-connection replacement automatically; an
explicit dependency array must include context changes.

A matching edit starts a fresh request at the same position while keeping the
component function and child counter state intact.

## Cleanup and validation

Normal Infoview unmount runs React cleanup and unsubscribes notifications while
leaving the VIR runtime alive (surviving callbacks still run stale guards);
explicit disposal or a fatal Wasm trap blocks further Lean entry via the
`unlessAborted` guard ([runtime disposal contract](../../docs/reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal)).

For the real-server browser acceptance check, see
[Infoview RPC and lifetime checks](../../docs/HARNESS.md#infoview-rpc-and-lifetime-checks).
