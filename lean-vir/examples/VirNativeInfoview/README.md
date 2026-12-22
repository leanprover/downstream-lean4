# Native Infoview goal panel example

This experimental example hosts a Lean-authored goal panel and interactive code
renderer inside the existing Infoview (it does not replace the Infoview shell).
Reference baseline: `@leanprover/infoview` `0.13.0` (commit
`66528403779d277160f1e9b9ee54de1ac24b8fec`, `goals.tsx` and
`interactiveCode.tsx`).

## Try it in VS Code

For an unpublished VIR revision, first
[build and export `VIR_RUNTIME_PACK`](../../docs/HARNESS.md#testing-an-unpublished-infoview-widget)
and launch VS Code from that shell (closing any existing VS Code process first)
so the Lean server inherits `VIR_RUNTIME_PACK`. Open the VIR checkout with the
Lean 4 extension enabled (no dev server needed).

1. **Side-by-side comparison ([Comparison.lean](Comparison.lean)):** Place the
   cursor in the proof at the bottom and move across `constructor` / `exact`.
   Both panels share the Lean goal panel (with independent settings); one uses
   the Lean interactive-code renderer and the other embeds upstream TypeScript
   `InteractiveCode`.
2. **Standalone Lean panel ([VirNativeInfoview.lean](../VirNativeInfoview.lean)):**
   Uses only the Lean renderer.
   *(Other interactive widget demos: [ReactTamagotchiWidget.lean](../ReactTamagotchiWidget.lean)
   and minimal [ReactProofWidgetHello.lean](../tutorials/ReactProofWidgetHello.lean).)*

In the Lean panel:
- Click or press Enter/Space on Case / "Expected type" disclosure triangles to
  collapse/expand while keeping state mounted.
- Hover a term for 0.5 s to float its type popup; click the term or pin icon to
  pin/unpin, or press Escape / close.
- Click Copy beside the goal count to copy the full unfiltered state ("Copied" /
  "Copy failed").

If a widget stalls after editing imported modules, rebuild and run **Lean 4:
Server: Restart Server**:

```sh
lake build Vir VirInfoview VirExamples +VirNativeInfoview.Comparison
npm run build:demo-package
```

## Architecture & components

| Module | Responsibility |
| --- | --- |
| [Goals.lean](Goals.lean) | Filtering and unfiltered clipboard formatting |
| [GoalPanel.lean](GoalPanel.lean) | Tactic goals, expected type, settings, collapse, and clipboard feedback |
| [InteractiveCode.lean](InteractiveCode.lean) | Tagged `CodeWithInfos`, `infoToInteractive` RPCs, and pinned popups |
| [Hover.lean](Hover.lean) | Hover delays, portals, geometry updates, and cleanup |
| [Composition.lean](Composition.lean) | Thin boundary embedding upstream `InteractiveCode` (`<Upstream fmt={fmt}/>`) |

`Composition.lean` receives the upstream component from the same Infoview
instance as its contexts (failing explicitly if unavailable; deprecated
`RpcContext` alone is insufficient for popups) and forwards `fmt` and nested
`RpcPtr` handles unchanged via native JSX props.

## Data, hover, and clipboard invariants

- **Native data stays native:** `CodeProps` (`fmt : CodeWithInfos`) is a
  compile-time JSX schema read via `js_field%` with no `WithData` box;
  `Props.WithData` + `LeanRef` hold internal Lean settings/state. Stable
  component factories are built outside render, and popup child slots stay
  stable so opening a popup does not remount nested terms.
- **Documentation strings:** Omitted/`undefined`/`null` render nothing; empty
  strings render nothing; nonempty strings render literally (including Markdown
  markers); non-string present values must pass `Js.String.fromAny` (no JS
  `String(...)` coercion).
- **Hover & popup RPCs:** Hover policy is Lean-owned; a browser layout effect
  positions the popup before paint (including when a reply replaces the smaller
  loading label), and nested popups keep their ancestor chain open. Each passive
  setup creates a fresh `AbortSignal` guarding direct Lean callbacks via
  [InfoviewRequest.lean](../InfoviewRequest.lean) and checks immutable request
  keys inside pure state updaters. Closed tags ignore reference updates;
  opening or changing session/info while open mints a fresh key.
- **Hover lifetime.** Hover and floating popups use the same
  [signal-based effect cleanup](../../docs/guides/REACT.md#effect-cleanup).
  Hiding a tag under Suspense or unmounting it cancels its timer and
  disconnects geometry observers. Revealing it keeps pinned popups and drops
  transient highlights and previews. React can run cleanup after the browser
  provider retires. For a [shared map](../../docs/reference/HOST_BINDINGS.md#active-resources),
  unmount the panel before disposing its runtime.
- **Clipboard feedback:** Each click clears the label and assigns a unique
  write identity checked by the state updater so late results never overwrite
  newer feedback. A layout cleanup cancels pending feedback on editor/goal
  changes, Suspense hide, or unmount (cancellation does not undo the write).
  See [UI cleanup versus runtime disposal](../../docs/reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal).

## Limitations

Not yet implemented: expression selection, modifier-click definition navigation,
context menus, persisted settings, full upstream tooltip geometry, and rendered
Markdown/math in doc popups. Messages and pinned source positions belong to the
surrounding Infoview shell.

In development/StrictMode, the upstream comparison panel can show
`RequestCancelled` after popup-effect replay (investigate with
`VIR_INFOVIEW_COMPOSITION_MODE=development CHROMIUM=/path/to/chromium npm run test:infoview:composition`).

## Run the checks

After [repository setup](../../docs/HARNESS.md#setup) (and exporting
`VIR_RUNTIME_PACK` on unpublished revisions):

```sh
CHROMIUM=/path/to/chromium npm run test:infoview:native
CHROMIUM=/path/to/chromium npm run test:infoview:composition
npm run check:bindings
npm run build:demo-package
npm run test:infoview
```

Outputs and previews are written to `build/native-infoview-port/`. The
composition test mounts the real upstream host with live Lean RPCs using
synthetic widget discovery (it is not a full VS Code window test).
