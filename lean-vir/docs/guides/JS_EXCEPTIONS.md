# Catching synchronous JavaScript throws in Lean

`RuntimeM`, `DomM` and the `ReactM` alias have one error type,
`Lean.Vir.Error`: a Lean error (`.lean message`) or a value JavaScript threw
(`.js value`). As with `catch (e)` in TypeScript, `try … catch e => …` catches
both:

```lean
open Lean.Vir
open scoped Lean.Vir.Js

def parseOrEmpty (text : Js.String)
    (shouldRecover : Js.Any → RuntimeM Bool) : RuntimeM Js.Any := do
  try
    Js.JSON.parse text
  catch
    | .js value =>
      if ← shouldRecover value then Js.JSON.parse (← js#"[]")
      else throw (.js value)
    | e => throw e
```

`.js value` holds the exact thrown JS value (objects, symbols, `null`,
`undefined`) without stringification or realm checks. Filter for the errors you
expect and rethrow the others with `throw e`. A handler reads an error as
TypeScript does:

```lean
open Lean.Vir

def parse? (text : Js.String) : RuntimeM (Option Js.Any) := do
  try
    return some (← Js.JSON.parse text)
  catch e =>
    if (← e.name?) == some "SyntaxError" then return none
    throw e
```

- `e.name?` is the thrown value's string `name`, such as `"SyntaxError"` or
  `"TypeError"`, and `"Error"` for a Lean error.
- `e.message` is the string `message`, or `String(value)` for a thrown value
  without one.
- `e.as? View` narrows a thrown value, as `instanceof` does: `e.as? Js.Error`
  for any `Error` from any realm, or a browser view. A Lean error gives `none`.
- `e.toJs` converts the error to a JavaScript value: the thrown value itself, or
  a new `Error` with a Lean error's message. An error that escapes an export is
  reported as [Boundary guarantees](#boundary-guarantees) describes.

Reading `name?` and `message` never throws, even for a value whose getters do.

| TypeScript | Lean |
| --- | --- |
| `try { a() } catch { b() } finally { c() }` | `try a catch _ => b finally c` |
| `catch (e) { …; throw e }` | `catch e => …; throw e` |
| `e.name === "SyntaxError"` | `(← e.name?) == some "SyntaxError"` |
| `e.message` | `← e.message` |
| `e instanceof Error` | `(← e.as? Js.Error).isSome` |
| `throw new Error("bad state")` | `throw (.new "bad state")` |
| `throw value` | `throw (.js value)` |
| fall back on failure | `a <|> b` |
| keep the outcome as a value | `observing a : RuntimeM (Except Error α)` |

After catching a recoverable throw, the handler and any `finally` block may call
JavaScript again. Nested finalizers run inside-out before the enclosing handler;
if multiple finalizers throw recoverable exceptions, the last one wins. Keep
protected regions small.

## `RuntimeM` is not `IO`

`RuntimeM` runs over a world token that only VIR creates, so Lean's `IO`
functions do not type-check in VIR code, even after unfolding `RuntimeM`.
Lean's file, process and console functions do not work in the browser. Use the
JavaScript API instead, such as `Browser.Console.log`. For the same reason,
exports, startup hooks, callbacks and JavaScript imports cannot have an `IO`
type. Use `RuntimeM`, `DomM` or `ReactM`.

`throw (IO.userError "…")` does not compile in these monads either: a monad
has exactly one untyped error type. Write `throw (.new "…")`.

Native code, such as a test under `lake test`, runs a runtime action with
`RuntimeM.run : RuntimeM α → IO α`. A Lean error becomes an `IO.userError` with
the same message.

A module initializer is the one place where a VIR program still uses `IO`. Use
`RuntimeM.run` there to create state that exports share:

```lean
initialize counter : RuntimeRef Nat ← (RuntimeRef.new 0).run

@[vir_export] def next : RuntimeM Nat := do
  counter.modify (· + 1)
  counter.get
```

## Which failures are recoverable?

Recovery follows the **exact JavaScript function** VIR invokes—binding names and
Lean types alone cannot enable it. Wrapping, binding, or replacing either
built-in provider loses opt-in, and there is no public switch for custom
bindings.

| Failure source | What the caller can do |
| --- | --- |
| Lean error (`throw (.new "…")`) | Handle with `catch` and continue. |
| Synchronous throw from built-in `js.json.parse` / `js.decodeURIComponent` | Handle with `catch`, which receives `.js value`; further host calls can proceed in the same invocation. |
| Synchronous throw from any other effectful binding | Catch in JavaScript around the export/callback call; Lean cannot turn that invocation into a success. |
| Throw from a pure host import, or a Wasm trap | Create a fresh runtime; the instance is permanently retired (even if a JS provider catches a nested trap). |
| Promise rejection or later callback | Handle on the Promise or inside that callback. |

Recovery requires a live runtime, successful host-call rollback, and a free
resource root. Rollback does **not** undo arbitrary DOM or application
mutations, so recovery alone never guarantees a safe retry.

### Why non-recoverable throws still fail in JS

When an effectful binding without opt-in throws, VIR records the JS failure and
raises a Lean error (`.lean "JavaScript host import failed"`) to unwind Lean.
Lean can catch it for Lean-only cleanup (`finally`), but further host calls stay
blocked for the rest of that invocation and the outer JS call still throws. An independent call can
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
open Lean.Vir

@[vir_js "app.validAbsolute"]
opaque validAbsolute (text : Js.String) : RuntimeM Bool
```

Let unexpected exceptions propagate to the JS caller.

## Boundary guarantees

- Host-call rollback finishes before control returns to Lean, so inner
  `finally` blocks can perform JS cleanup safely.
- Uncaught `.js` values cross named calls, callbacks, and `RuntimeM.run`
  (even when default host bindings are disabled). At the JS
  boundary, same-realm `Error` instances preserve identity and other thrown
  values (including cross-realm `Error`s) are wrapped with the original value
  as `cause`.
- The loader verifies binary call-effect tags against the manifest before
  initialization; see [call effects](../reference/IRPKG_FORMAT.md#call-effects)
  and [matching runtime assets](../reference/JS_RUNTIME_API.md#matching-runtime-assets).
