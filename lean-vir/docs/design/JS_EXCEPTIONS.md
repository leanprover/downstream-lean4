# Catching synchronous JavaScript throws in Lean

Only the two built-in providers for `Js.JSON.parse` (`"js.json.parse"`) and
`Js.decodeURIComponent` (`"js.decodeURIComponent"`) support catching
synchronous JavaScript throws in Lean today. Use a typed handler in
`RuntimeM`, `DomM` or the `ReactM` alias around the operation you expect to
fail.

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

The handler can receive any synchronous throw from the parser, including
errors unrelated to invalid JSON. Supply a predicate that recognizes the
failures your application can handle. The example returns an empty array
for those failures and rethrows everything else.

The handler receives the original JavaScript value in `e.value : Js.Any`.
This includes objects, symbols, `null` and `undefined`. Catching the value
requires no stringification, property access or realm check. Lean code
can also raise a `Js.Exception` directly from any `Js.Any` value without
calling a host binding. Both construction and rethrow preserve the value.

```lean
def raiseJs (value : Js.Any) : RuntimeM Unit :=
  throwThe Js.Exception ⟨value⟩
```

After a recoverable throw, a handler or `finally` block can call JavaScript
again. Nested finalizers run from the inside out before the enclosing
handler. If several finalizers throw recoverable exceptions, the last one
wins. Keep the protected region small.

## Migrating existing handlers

Untyped `catch` and `<|>` still select `IO.Error`. Code using them around
`Js.JSON.parse` or `Js.decodeURIComponent` still compiles, but recoverable
throws from these providers now bypass the fallback. Previously, Lean could
run the fallback while the original failure remained pending for the JS
caller. Use `catch e : Js.Exception` for recovery and `finally` for cleanup
that must run on either error path. You can handle both error types in
one `try`.

`RuntimeM` now uses `EIO RuntimeFailure`. If you used `unfold RuntimeM` to
run an `IO` action, move that action to the enclosing `IO` block and call
`RuntimeM.run` there. Handle JS exceptions inside the runtime action before
they reach the JS caller.

## Which failures are recoverable?

Recovery follows the **JavaScript function** VIR calls. The binding name
and Lean type alone cannot enable it. A wrapper, bound function
or replacement has a different identity and loses the built-in opt-in.
The marker and helper are internal. There is no public switch to enable
this behavior on a custom binding.

| What failed? | What can the caller do? |
| --- | --- |
| An ordinary Lean `IO.Error` | Handle it with an untyped `catch` and continue. |
| A synchronous throw from either built-in above | Handle it with `catch e : Js.Exception`. A successful recovery allows more host calls in the same invocation. |
| A synchronous throw from another effectful binding | Catch the failure in JavaScript around the export or callback invocation. Lean cannot turn that invocation into a success. |
| A throw from a pure host import, or a Wasm trap | Create a fresh runtime. Even if a provider catches a nested Wasm trap, the instance is retired. |
| A Promise rejection or a later callback | Handle the failure on the Promise or in the callback itself. |

To recover, VIR needs a live runtime, successful cleanup of the host call
and a resource root to retain the thrown value. Cleanup
does not undo arbitrary application or DOM changes. Recovery alone never
guarantees a safe retry.

### Why the JS caller still sees a failure

When an effectful binding without opt-in throws, VIR records the failure for
the JavaScript caller and uses an `IO.Error` to stop the Lean action. Lean
can catch that error and run Lean-only cleanup, including in `finally`.
Further host calls stay blocked for the rest of that invocation. Even if
Lean returns a fallback value, the original JS call still throws. An
independent call can proceed if the runtime remains live and healthy.

Lookup, argument conversion, result lowering, unexpected Promises and
failed rollback also follow the [host failure rules](../guides/JS_API.md#errors-and-recovery).
A failed rollback can produce an `AggregateError`. If a provider or its
cleanup disposes the runtime, no further JS work can run on that instance.

## Handling expected failures in custom bindings

For example, `Browser.URL.createAbsolute` can throw for invalid input.
A Lean `catch e : Js.Exception` around that call cannot recover. If you
control the binding and only need to validate an absolute URL, give the
check its own name and return a boolean. Include this entry in the
`hostBindings` map.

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

Declare the matching import in Lean. The `false` result lets Lean choose
a fallback and continue calling JavaScript.

```lean
open Lean.Vir Lean.Vir.Browser

@[vir_js "app.validAbsolute"]
opaque validAbsolute (text : Js.String) : DomM Bool
```

Choose a [supported boundary type](../reference/HOST_BINDINGS.md#lean-boundary-types)
that represents the expected outcome. An ordinary `@[vir_js]` import
cannot return Lean `Option` or `Except` directly. Build those in a Lean
wrapper if useful. Let unexpected exceptions propagate to the JS caller.

## How exceptions cross the boundary

The host import completes rollback before returning to Lean. This lets
an inner `finally` perform JS cleanup before an outer handler takes over.

1. Each runtime import receives an empty exception slot on its stack frame.
   The host roots a recoverable thrown value, writes the handle into the
   slot and returns zero. No JS value doubles as a sentinel.
2. The trampoline returns a Lean error carrying `RuntimeFailure.js`.
   The other constructor, `RuntimeFailure.io`, carries ordinary `IO.Error`
   values. Lean's `EIO RuntimeFailure` handles propagation and cleanup.
3. An uncaught JS exception reaches the named call or closure boundary
   while the result still owns the handle. `RuntimeM.run` uses a native
   extern to report the same value before returning an IO failure. This
   works with default host bindings disabled. Catch inside the runtime
   action if you need to recover before returning to IO.

The public JS boundary preserves same-realm Error identity. It wraps
other thrown values, including cross-realm Errors, with the original
value as `cause`. A Lean IO error that has already crossed into JS can
reach another provider as an ordinary JS Error.

## Package and runtime agreement

The [call effects](../reference/IRPKG_FORMAT.md#call-effects) distinguish
pure, ordinary IO and runtime error layouts. The loader compares binary
export and import tags with the manifest before initialization. Each
closure takes its effect from its validated manifest signature. As with
argument types, the signature must describe the compiled Lean function.

Build the SDK, JS, Wasm and packages together. The
[package guide](../guides/PACKAGES.md) lists the required versions.
