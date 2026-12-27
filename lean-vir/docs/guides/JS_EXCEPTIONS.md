# Catching synchronous JavaScript throws in Lean

`RuntimeM`, `DomM` and the `ReactM` alias have one error type,
`Lean.Vir.Error`: a Lean error (`.lean message`) or a value JavaScript threw
(`.js value`). As with `catch (e)` in TypeScript, `try … catch e => …` catches
both, for every `RuntimeM`/`DomM`/`ReactM` host import (built-in, custom,
wrapped or overridden):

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
  `"TypeError"`, and `"Error"` for a Lean error. A Lean error that leaves a
  callback or export and comes back through JavaScript is a `.js` value named
  `"LeanError"`.
- `e.message` is the string `message` when available, otherwise a string
  description of the value (falling back to the `Object.prototype.toString` tag
  when `String(value)` fails, such as for `Object.create(null)`).
- `e.as? View` narrows a JavaScript value and gives `none` for a Lean error.
  Native browser checks work across frames, where `instanceof` can fail.
  `e.as? Js.Error` uses `Error.isError` when available. On older engines,
  a custom `Symbol.toStringTag` can fool the fallback check.
- `e.toJs` converts the error to a JavaScript value: the thrown value itself, or
  a new `Error` with a Lean error's message.

For a JavaScript value, `e.name?` and `e.message` need the `js.error.nameOf`
and `js.error.messageOf` bindings respectively; missing bindings or custom
overrides can throw. Under VIR's
[cooperative-JS assumptions](../development/REVIEW_ASSUMPTIONS.md#cooperative-javascript),
the default provider handles ordinary JS values (including `Error`,
`DOMException`, primitives, `null`, `undefined`, and objects without a string
`name`/`message`) and falls back to `none`, `String(value)`, or the
`Object.prototype.toString` tag for values `String` rejects (such as
`Object.create(null)`). Rethrowing with `throw e` needs neither binding.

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

### DOM exceptions

Browser APIs usually throw a `DOMException`. A binding's documentation names
the failures VIR knows about, for example "Throws a SyntaxError DOMException
for an invalid selector". Check `e.name?`, as in TypeScript, or narrow the
value with `e.as? DOMException` when only a DOM failure will do. Rethrow the
rest.

```lean
open Lean.Vir Lean.Vir.Browser

/-- Returns `none` for a native SyntaxError DOMException and rethrows other values. -/
def queryAll? (root : Element) (selector : Js.String) :
    DomM (Option (Js.NodeList Element)) := do
  try
    return some (← root.querySelectorAll selector)
  catch e =>
    let some _ ← e.as? DOMException | throw e
    if (← e.name?) == some "SyntaxError" then return none
    throw e
```

Keep the two checks separate. In a Lean `do` block, `(← e.name?)` on the
right of `&&` can run even when the left side is false. The early rethrow
avoids reading `name` on unrelated values. A custom provider that throws a
genuine `SyntaxError` `DOMException` also matches.

Catching a throw does not undo what the browser already did. For example,
`replaceChildren` with several children can move them before it throws.

### Scope of a handler

`try`/`catch` covers **synchronous** throws only (just like a TypeScript `try`
around an un-awaited Promise). Handle Promise rejections on the Promise
with `promise.catch fun e => ...`, where `e` is the same `Error`.

After catching a throw, the handler and any `finally` block may call JavaScript
again. Nested finalizers run inside-out before the enclosing handler; if
multiple finalizers throw, the last one wins. Keep protected regions small.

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

## Which failures are catchable?

| Failure source | What the caller can do |
| --- | --- |
| Lean error (`throw (.new "…")`) | Handle with `catch` and continue. |
| Synchronous throw from any `RuntimeM`/`DomM`/`ReactM` binding (built-in, custom, wrapped or replaced) | Handle with `catch`, which receives `.js value`; further host calls can proceed in the same invocation. |
| Missing binding, wrong arity, value conversion failure, or unexpected Promise in a `RuntimeM` import | Handle with `catch` as a host `Error` (`TypeError` for lookup, arity, primitive conversion, and unexpected Promises; `.js value`) after VIR rolls back its transaction. |
| Failed transactional rollback (`AggregateError`), resource-root exhaustion, throw from a **pure** host import, or a Wasm trap | **Terminal fault:** permanently retires the runtime (`runtime.failure`), even if an outer JS provider catches a nested error. Create a fresh runtime. |
| Promise rejection or later callback | Handle on the Promise or inside that callback. |

VIR rolls back its own transactional allocations (timers, animation frames,
dismissal layers, React roots, abortable subscriptions/observers) before
delivering a catchable error to Lean. Rollback does **not** undo arbitrary DOM
or application mutations, so recovery alone never guarantees a safe retry.

## Boundary guarantees

- Host-call rollback finishes before control returns to Lean, so inner
  `finally` blocks can perform JS cleanup safely. Matching SDK copies in one
  realm share the rollback transaction stack.
- Uncaught `.js` values leave exports, callbacks, and startup hooks as the
  **exact thrown JavaScript value** (`Object.is` identity, uninspected—whatever
  value was thrown, including `Error`, cross-realm `Error`, `DOMException`,
  primitives, `null`, `undefined`, ordinary `Proxy` objects, and values React
  throws to suspend), even when default host bindings are disabled.
- Uncaught `.lean message` errors leave exports, callbacks, and startup hooks
  as a [`LeanError`](../reference/JS_RUNTIME_API.md#errors-and-recovery) with
  that message.
- Terminal faults (failed rollback, resource-root exhaustion, pure-import
  throws, Wasm traps, and failed module initializers) latch `runtime.failure`
  permanently and cannot be swallowed by an enclosing Lean handler or JS
  binding.
- The loader verifies binary call-effect tags against the manifest before
  initialization; see [call effects](../reference/IRPKG_FORMAT.md#call-effects)
  and [matching runtime assets](../reference/JS_RUNTIME_API.md#matching-runtime-assets).
