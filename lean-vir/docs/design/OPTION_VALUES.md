# Native Option values

`Option α` uses `{ kind: "none" }` or `{ kind: "some", value }` for every `α`
across ordinary calls, callbacks, and nested object fields.

A nullable/bare-payload mapping collapses distinct Lean values:

| Lean value | Retired nullable JS value | Re-lowered as |
| --- | --- | --- |
| `none : Option (Option Nat)` | `null` | `none` |
| `some none : Option (Option Nat)` | `null` | `none` |
| `some () : Option Unit` | `undefined` | `none` |
| `some null : Option Js.Any` | `null` | `none` |
| `some undefined : Option Js.Any` | `undefined` | `none` |

Uniform constructor objects preserve the outer constructor independently of the
payload, match custom inductives, and avoid type-dependent nullability rules:

- `some` requires an own `value` property; `Unit` still lifts to `undefined`,
  and resources preserve exact JS identity or opaque `JSL` ownership.
- All structure fields are required; supply `{ kind: "none" }` explicitly for
  absent `Option` fields.
- For JavaScript nullable or optional APIs, use the exact `Js.Nullable` and
  `Js.UndefinedOr` boundaries instead.
- Retired nullable `Option` inputs are rejected under the
  [API change policy](../../CONTRIBUTING.md#api-changes).
- For JSON transport (where `Unit` becomes `null` and `BigInt` becomes decimal
  strings), see the [JSON-safe contract](JSON_SAFE_VALUE_CODEC.md).
