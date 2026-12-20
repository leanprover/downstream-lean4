# Catching synchronous JavaScript throws in Lean

Only the two built-in providers for `Js.JSON.parse` (`"js.json.parse"`) and
`Js.decodeURIComponent` (`"js.decodeURIComponent"`) support catching synchronous
JavaScript throws in Lean. Wrap expected failures with `catch e : Js.Exception`
in `RuntimeM`, `DomM`, or the `ReactM` alias:

```lean
open Lean.Vir
open scoped Lean.Vir.Js

def parseOrEmpty (text : Js.String)
    (shouldRecover : Js.Any → RuntimeM Bool) : RuntimeM Js.Any := do
  try
    Js.JSON.parse text
  catch e : Js.Exception =>
    if ← shouldRecover e.value then
      Js.JSON.parse (← js#"[]")
    else
      throwThe Js.Exception e
```

`e.value : Js.Any` holds the exact thrown JS value (objects, symbols, `null`,
`undefined`) without stringification or realm checks. Always filter for errors
you actually expect and rethrow others. Lean can also throw a `Js.Exception`
directly from any `Js.Any` via `throwThe Js.Exception ⟨value⟩`.

After catching a recoverable throw, the handler and any `finally` block may call
JavaScript again. Nested finalizers run inside-out before the enclosing handler;
if multiple finalizers throw recoverable exceptions, the last one wins. Keep
protected regions small.

## Migrating existing handlers

- **Untyped `catch` / `<|>` catches `IO.Error` only:** It does **not** catch
  `Js.Exception`. Use `catch e : Js.Exception` for JS recovery (you can handle
  both in one `try`) and `finally` for unconditional cleanup.
- **`RuntimeM` is `EIO RuntimeFailure`:** Run host-level `IO` actions in the
  enclosing `IO` block around `RuntimeM.run` (rather than `unfold RuntimeM`),
  and catch `Js.Exception` inside `RuntimeM` before calling `RuntimeM.run`.

## Which failures are recoverable?

Recovery follows the **exact JavaScript function** VIR invokes—binding names and
Lean types alone cannot enable it. Wrapping, binding, or replacing either
built-in provider loses opt-in, and there is no public switch for custom
bindings.

| Failure source | What the caller can do |
| --- | --- |
| Ordinary Lean `IO.Error` | Handle with untyped `catch` and continue. |
| Synchronous throw from built-in `js.json.parse` / `js.decodeURIComponent` | Handle with `catch e : Js.Exception`; further host calls can proceed in the same invocation. |
| Synchronous throw from any other effectful binding | Catch in JavaScript around the export/callback call; Lean cannot turn that invocation into a success. |
| Throw from a pure host import, or a Wasm trap | Create a fresh runtime; the instance is permanently retired (even if a JS provider catches a nested trap). |
| Promise rejection or later callback | Handle on the Promise or inside that callback. |

Recovery requires a live runtime, successful host-call rollback, and a free
resource root. Rollback does **not** undo arbitrary DOM or application
mutations, so recovery alone never guarantees a safe retry.

### Why non-recoverable throws still fail in JS

When an effectful binding without opt-in throws, VIR records the JS failure and
raises an `IO.Error` to unwind Lean. Lean can catch that `IO.Error` for
Lean-only cleanup (`finally`), but further host calls stay blocked for the rest
of that invocation and the outer JS call still throws. An independent call can
succeed if the runtime remains live and healthy. Lookup, conversion, lowering,
unexpected Promises, and failed rollback (`AggregateError`) follow the
[host failure rules](../reference/JS_RUNTIME_API.md#errors-and-recovery).

## Handling expected failures in custom bindings

For custom bindings or built-ins without opt-in (such as
`Browser.URL.createAbsolute`), catch the expected error on the JS side and
return a [supported boundary value](../reference/HOST_BINDINGS.md#lean-boundary-types)
(ordinary `@[vir_js]` imports cannot return Lean `Option` or `Except` directly;
wrap the result in Lean if desired):

```js
const hostBindings = {
  "app.validAbsolute": text => {
    try {
      new URL(text);
      return true;
    } catch (error) {
      if (error instanceof TypeError) return false;
      throw error;
    }
  }
};
```

```lean
open Lean.Vir Lean.Vir.Browser

@[vir_js "app.validAbsolute"]
opaque validAbsolute (text : Js.String) : DomM Bool
```

Let unexpected exceptions propagate to the JS caller.

## Boundary mechanics

Host rollback completes before control returns to Lean so inner `finally` blocks
can perform JS cleanup:

1. Each runtime import receives an empty stack-frame exception slot; on a
   recoverable throw, the host roots the JS value into that slot and returns
   zero (no JS value doubles as a sentinel).
2. The trampoline constructs `RuntimeFailure.js` (distinct from
   `RuntimeFailure.io`), which `EIO RuntimeFailure` propagates.
3. Uncaught `Js.Exception` values cross named calls, callbacks, and
   `RuntimeM.run` (via a native extern that works even with default host
   bindings disabled). The JS boundary preserves same-realm `Error` identity and
   wraps other values (including cross-realm `Error`s) with the original value
   as `cause`.

The loader verifies binary call-effect tags against the manifest before
initialization; see [call effects](../reference/IRPKG_FORMAT.md#call-effects)
and [matching runtime assets](../reference/JS_RUNTIME_API.md#matching-runtime-assets).
