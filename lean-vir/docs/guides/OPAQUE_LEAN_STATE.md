# Opaque Lean state (`JSL α`)

Use `JSL α` when Lean owns an application model or closure and JavaScript only
needs to hold onto it and pass it back—without converting the value across the
boundary.

## Lean side

Wrap and unwrap Lean values with `LeanRef.toJSL` and `LeanRef.fromJSL` from
`Vir.Js` (excerpt from [ManagedCore.lean](../../fixtures/runtime/ManagedCore.lean)):

```lean
open Lean.Vir

namespace ManagedCore

@[vir_export] def buildHeld (count : Nat) : RuntimeM (JSL (Array Nat)) :=
  LeanRef.toJSL (List.range count).toArray

@[vir_export] def advanceHeld (held : JSL (Array Nat)) (delta : Nat)
    : RuntimeM (JSL (Array Nat)) := do
  let values ← LeanRef.fromJSL held
  LeanRef.toJSL (values.map (· + delta))

@[vir_export] def summarizeHeld (held : JSL (Array Nat)) : RuntimeM String := do
  let values ← LeanRef.fromJSL held
  pure s!"{values.size}:{values.foldl (· + ·) 0}"

end ManagedCore
```

`JSL` can also wrap Lean closures (such as `JSL (Unit → String)` in
`ManagedCore.makeSummaryHeld` / `invokeSummaryHeld`), which remain valid even
after JavaScript drops the original model carrier.

## JavaScript side

With the standard [application setup](APPLICATION_SETUP.md) and
`createProgram`, pass the opaque handles back to the same program:

```js
try {
  let original = program.call("ManagedCore.buildHeld", 10);
  let advanced = program.call("ManagedCore.advanceHeld", original, 1);
  const later = program.call("ManagedCore.makeSummaryHeld", advanced);

  console.log(program.call("ManagedCore.summarizeHeld", original)); // "10:45"
  console.log(program.call("ManagedCore.summarizeHeld", advanced)); // "10:55"
  original = null;
  advanced = null;
  console.log(program.call("ManagedCore.invokeSummaryHeld", later)); // "10:55"
} finally {
  program.dispose();
}
```

You can also schedule deferred calls against a held carrier (for example with
`setTimeout`) while the program stays active; cancel timers and drop references
on UI unmount.

## Ownership and limits

- **Runtime-local only:** Carriers are ordinary JS objects with private runtime
  associations—not arrays or callable JS functions. `JSON.stringify`, property
  copying, or structured cloning does not preserve their Lean payload. For
  persistence or wire transport, use
  [JSON-safe codecs](JSON_SAFE_CODECS.md) (see
  [Data boundaries](DATA_BOUNDARIES.md)).
- **Fresh carrier per `toJSL`:** Each `LeanRef.toJSL` call allocates a new JS
  object. In React, retain and forward an existing JS carrier—or use
  `RuntimeRef`—when you need stable object identity for `useMemo` or effect
  dependency arrays.
- **Disposal:** Carriers die when `program.dispose()` runs. There is no public
  per-value release or GC collection deadline; cancellation does not interrupt
  an in-flight synchronous Lean call. When a host needs a real JS function, use
  converted Lean callbacks (`Js.Function.ofLean*`). See
  [lean-backed JavaScript values](../reference/HOST_BINDINGS.md#lean-backed-javascript-values).
