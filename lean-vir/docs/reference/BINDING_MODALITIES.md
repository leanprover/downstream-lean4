# Generated Binding Modalities

The binding generator treats a shipped Lean declaration as a deterministic
translation of three reviewed inputs:

```text
pinned TypeScript declaration
  + library ABI profile
  + named, justified exceptions
  = generated binding operation
  = Lean source + explorer explanation
```

This keeps TypeScript as the authority for API shape while making the host ABI
choices explicit and reusable. The reviewed mapping identifies the TypeScript
operation, Lean declaration, and host target once; the generated binding
operation carries the operation's TypeScript-level type and derived modalities.

## Semantics Fidelity

An upstream-backed binding preserves the selected operation's types, absence,
mutation, identity, errors, timing and lifetime behavior. Explicitly named
conversions and adapters are classified separately. The runtime value and
ownership contract is in [HOST_BINDINGS.md](HOST_BINDINGS.md#semantic-fidelity);
this guide describes how generation represents and checks that contract.

### Type Parameter Fidelity

Preserving upstream type relationships is a correctness requirement. A binding
must not invent polymorphism, erase a meaningful type parameter, or replace a
constraint with a caller-selected result type. For example, TypeScript's
`Array<T>` index signature returns `T`, and `push` accepts `T` elements. A Lean
binding with an independent result or inserted-element parameter does not
preserve that contract. Heterogeneous arrays can use a represented union or
explicit `Js.Any`; they do not justify an implicit conversion to an unrelated
concrete type. Absence and out-of-bounds behavior remain separate obligations.

The same rule applies to tuple positions, generic callbacks and state/action
relationships. A coarse `Js`-resource classification is not evidence that these
relationships were preserved. Unsupported generic translation must fail closed
or remain an explicitly reported gap, not silently widen the declaration.

Agreement between configuration and generated Lean proves consistency, not
TypeScript conformance. Neither a `semantics: preserving` label nor a runtime
payload check establishes the correctness of the static type relationship.

The current independent relationship check is deliberately small:
`js-value-type-relationships.mjs` reads the descriptor's upstream `Array<T>`
binder, numeric index signature and `push(...items: T[]): number` shape, then
checks the configured receiver, item and result types before Lean emission.
Missing provenance or an unsupported upstream relationship is an error for
these operations, even with a `preserving` label. Mutation tests change both
the configured Lean types and the upstream descriptor relationships.

`Js.Array α` describes a native array indexed by the Lean view of an element.
Both insertion and indexing use that view. For example, `Js.Array Js.String`
stores native strings and `Js.Array Js.Any` stores arbitrary JavaScript values.
Lean-owned payloads require explicit `JSL` boxing. Arrays are invariant.
`Js.Array.push` selects the one-item arity of TypeScript's variadic method.
`Js.Array.get` follows TypeScript's **unchecked** `[n: number]: T` declaration:
holes and missing entries remain exact JavaScript `undefined`. It does not
implement `noUncheckedIndexedAccess` or turn `undefined` into `null`.
Callers perform any desired bounds checks explicitly; numeric bounds alone do
not detect sparse-array holes.

Native two-position tuples use `Js.Tuple2 α β`. Typed `first` and `second`
projections return the corresponding views, `α` and `β`. React's `StateTuple` and
`ReducerTuple` aliases retain their position types. These VIR-owned projections
have a checked position contract and compile-time cross-type regressions; the
React aliases are still authored, not inferred from React's TypeScript overloads.
`NodeList.toArray` copies the collection while preserving the element view
from `Js.NodeList α` to `Js.Array α`.
Generated polymorphic wrappers use `JsHandleView` for Lean-side conversion
and call private imports with concrete resource signatures.
The selected Promise relationships below also have a bounded check. Other
reviewed protocol operations do not yet receive an independent generic
relationship check. These checks are not proof of all TypeScript semantics,
callback invocation, or provider behavior.

For VIR-owned dynamic `Object.get`, the same checker enforces an erased `Js.Any`
result, not a caller-chosen result parameter. The closed `Js.String.fromAny`
predicate has no type parameters and can return only `Js.String`. These are
explicit checked contracts with negative compile/configuration tests and native
predicate tests, not derived evidence for arbitrary TypeScript indexed access.
No generic narrowing from `Js.Any` to a `Js α` or `JSL α` is supplied.

### Selected Promise Relationships

The Promise bindings select explicit subsets of the pinned TypeScript
declarations, keeping their generic results:

| Lean operation | Selected TypeScript relationship |
| --- | --- |
| `thenValue` | `Promise<A>.then<B>` with a callback returning `B` |
| `thenPromise` | `Promise<A>.then<B>` with a callback returning native `Promise<B>`, a `PromiseLike<B>` |
| `thenValueWithRejection` | `then<B, B>` with both handlers returning `B`; `B \| B` is `B` |
| `catchValue` | `Promise<A>.catch<A>` with recovery returning `A`; `A \| A` is `A` |
| `thenVoid`, `thenVoidWithRejection` | handlers returning `undefined`, represented by `Unit` |

Every rejection handler receives `Js.Any`: TypeScript's rejection `any` supplies
no evidence for an arbitrary concrete error or Lean payload type. This boundary
exposes it as an unknown JavaScript value requiring explicit narrowing.

The generator verifies the upstream Promise binder, method parameters/defaults,
handler inputs and `R | PromiseLike<R>` alternatives, and result union before
checking the configured Lean types. Tests compile generic wrappers against the
pinned TS library (including native Promise/PromiseLike compatibility), mutate
upstream and configured relationships, and compile positive/negative Lean calls.
These are selected-relationship checks, not a general TS subtype checker.
Callback-local generic binders remain unsupported syntax rather than being
erased into references to outer parameters. The descriptor permits compatible
interface merging that adds a default, but the selected Array/Promise checks
still reject defaults or constraints outside their supported relationships.

These methods call native `.then`/`.catch` unchanged. **`thenValue` does not
exclude promises or thenables.** Native resolution recursively assimilates
returned thenables, including a previously ordinary object whose `then` changes.
Explicit TS generic instantiation admits approximations too: a value wrapper can
have static result `Promise<Promise<string>>` while native resolution settles to
a string. VIR preserves that selected TS relationship rather than erasing every
result or claiming to repair all upstream approximations.

Full overload inference, optional-handler breadth, distinct branch unions and
general PromiseLike/Awaited translation remain unsupported. A preserved TS
relationship is not proof of actual settlement shape, foreign callback behavior
or safe Lean heap recovery. Those payload obligations remain separate from
binding fidelity; these checks do not authorize unchecked `JSL` recovery.

### Reported Contract Claims

Each generated binding operation records this separately from provider and
reachability evidence:

- `preserving` claims that the generated contract preserves upstream-observable
  behavior;
- `changing` identifies an explicit semantic adapter;
- `unreviewed` is binding-author work and must never be presented as faithful;
- `vir-owned` and `local-contract` identify operations whose semantics do not
  come from an external upstream operation.

A TypeScript-derived operation without an operation exception and with an
unmodified single-signature call policy starts with a `preserving` contract
claim. The generator then folds in the ABI profile's receiver and resource
mapping facts; any changing fact makes the complete operation an adapter. A
method policy that selects an overload or changes the exposed parameter list
must set `semantics` and `reason`, unless an operation exception already
supplies that review. Exceptions and
`upstream-adapter` protocols likewise set `semantics` to `preserving` or
`changing`; until then the operation remains `unreviewed` in the author
workbench. This is a contract classification, not provider-behavior
verification. Provider dispatch, retention, rollback, and cleanup remain
separately trusted and tested.

### Direct Value Rule

Generated `Js` bindings transport the upstream value itself, not a VIR props,
node or collection representation. Builders and conversions have separate
names and contract classifications.

An immediate scalar resource mapping requires an upstream declaration in the
API group's descriptor. A TypeScript alias to `number` can map to `Float`, and
an alias to `boolean` can map to `Bool`.

## Separate Questions

Every operation answers separate representation, passing, and lifetime
questions. Combining these into a single “ownership” label hides important
differences.

| Axis               | Examples                                 | Meaning                                                                                                                               |
| ------------------ | ---------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------- |
| Representation     | `immediate`, `js-resource`               | How a TypeScript value crosses the Lean/JavaScript boundary.                                                                          |
| Argument passing   | `value`, `borrowed`, `owned`, `consumed` | What the runtime does with the argument for this invocation. `value` applies to immediate values; the other modes apply to resources. |
| Bridge retention | `call`, `until-release`, `runtime`       | Duration of the Lean-side ownership obligation described by the argument's `retention` metadata, not native JS reachability. |
| Result ownership   | `value`, `owned`, `borrowed`             | Whether a result is immediate or which side owns the returned resource.                                                               |
| Effect             | for example `dom` / `DomM`               | Which Lean host-effect carrier wraps the result.                                                                                      |

A borrowed Lean handle cannot have bridge retention beyond `call`; the
generator rejects that combination. This does **not** forbid the host from
retaining the exact JavaScript payload after the call. React may keep effect
callbacks and dependency arrays, and subscriptions may keep notification
callbacks. Those native references follow JavaScript reachability; converted
Lean callbacks retain their closure roots as described in
[Lean-backed JavaScript values](HOST_BINDINGS.md#lean-backed-javascript-values).
Neither `borrowed/call` nor dropping a Lean handle revokes those references.

These modes are runtime/ABI policy, not an affine Lean type system. `@&` marks
borrowed arguments for Lean's calling convention; it does not prevent a caller
from retaining a Lean alias. `consumed` marks a terminal operation that takes
the Lean argument and may terminate associated private effect state. It does
not revoke ordinary JavaScript aliases or make a second use unrepresentable in
Lean.

## ABI Profile

Each generated library has a named `generation.abiProfile` in its
`Vir/*.bindings.json` configuration. The browser profile currently says:

- every `Js` resource transports the exact JavaScript value; public host
  wrappers and payload envelopes are not an allowed profile;
- TypeScript `string` is represented faithfully as `Lean.Vir.Js.String`;
- TypeScript `void` is represented as immediate `Unit`;
- nullable resources use `Lean.Vir.Js.Nullable`;
- ordinary resource arguments and instance receivers are borrowed for one
  call;
- resource results are owned;
- operations run in `DomM`;
- `Document`, `Console`, and `Element` are explicit borrowed receivers;
  separate VIR-owned `current` operations expose the host globals where
  needed.

Binding-library configuration format version 2 makes semantic policy explicit.
Only exactly identical phantom marker names may use the short string form.
Nominal resources specify `representation: "view"`. Qualified or renamed Lean
types, and every host-global receiver choice, must
instead carry `semantics` plus `reason`. These are
operation-policy facts: a changing fact makes the generated operation an
adapter, while only identity mappings and explicitly preserving facts can
contribute to faithful coverage. This keeps widened phantom types and omitted
receivers from being promoted silently.

The normal property rules are therefore mechanical:

| TypeScript position             | Generated rule                                          |
| ------------------------------- | ------------------------------------------------------- |
| `string` argument               | `@& Lean.Vir.Js.String`, retained for the call          |
| `string` result                 | `Lean.Vir.Js.String`, owned result                      |
| `string \| null` argument       | `@& Lean.Vir.Js.Nullable Lean.Vir.Js.String`, retained for the call |
| instance receiver               | profiled resource marker with receiver passing/lifetime |
| configured host-global receiver | no Lean receiver argument                               |
| `void` result                   | `Unit`                                                  |

Unsupported TypeScript shapes fail generation. They are not silently converted
to opaque Lean types.

Descriptor options retain whether absence came from `null`, `undefined`, or
both. `Lean.Vir.Js.Nullable` represents only `T | null`;
`Lean.Vir.Js.UndefinedOr` represents `T | undefined` when the ABI profile opts
in with `resource.undefinedOrConstructor`. Both carry exact JS payloads.
Generation still rejects nullish unions (`T | null | undefined`) and optional
properties; neither is silently reduced to one absence case.

## Generated Binding Operations

`npm run generate:lean-bindings` creates one operation record for every
selected TypeScript operation and every reviewed protocol operation.
It renders the Lean declarations and the binding-policy portions of the
explorer from those records. The records remain an in-memory generation model;
the consolidated explorer report includes them where binding authors need to
inspect their policy and provenance.

Each operation records:

- the TypeScript member, selected signature or accessor shape, source location,
  display text, and upstream documentation;
- the host target and Lean declaration name;
- the effect;
- global or argument receiver policy;
- every argument's Lean type, representation, passing, and retention;
- the result's Lean type, representation, and ownership;
- any operation-specific private active-effect role;
- correspondence and semantic fidelity as separate operation facts;
- provenance for every derived choice;
- the reason for any explicit exception;
- a protocol's machine-readable upstream relation.

The checked-in `Vir/**/Generated.lean` declarations and the explorer's conversion
policy panels are rendered from these records.

## Property Selection

A writable TypeScript property has independent getter and setter operations.
Selecting the property normally requires mappings for both. When VIR ships
only one direction, the other accessor must use an explicit missing-accessor
mapping with `missing: true` and a non-empty `note`; silently dropping it fails
generation. The missing direction remains a visible upstream coverage gap and
an author-workbench action.

Accessor mappings may set `receiverName` and setter `parameterName` to preserve
existing Lean binder names without treating spelling as a semantic exception.
Type or modality differences still require a justified
`generation.exceptions` entry. Canvas `fillStyle` and `strokeStyle`, for
example, use the opaque JavaScript-owned `CanvasStyle` marker for their faithful
raw getter/setter pairs. `CanvasStyle.ofString` is a separate explicit
conversion into the string arm of that union; callers pass the converted value
to the faithful generated property setter.

## Method Selection

A uniquely signed TypeScript method needs no method policy. A
`generation.methodPolicies` entry records only a choice or specialization that
cannot be inferred from that declaration:

```json
"methodPolicies": {
  "CanvasRenderingContext2D.fill": {
    "signature": 0,
    "semantics": "preserving",
    "reason": "The selected overload is fill(fillRule?), and omitting fillRule preserves its nonzero default."
  },
  "Element.querySelector": {
    "signature": 4
  }
}
```

The generator selects a unique function signature automatically. An integer
selects a zero-based overload explicitly. A required
parameter can be omitted only by naming it in `omittedRequiredParameters` and
providing a justified operation exception; this deliberately marks a reviewed
signature projection rather than a faithful translation. Overload selection,
rest-parameter omission, optional-parameter forwarding, fixed arguments, and
parameter projection must carry `semantics` plus `reason` when no operation
exception classifies the change.

Optional parameters that are neither forwarded nor fixed are omitted by
default: the generated call stops before the first of them, exactly like a
shorter JavaScript call, so the host applies its own default. Omission needs no
policy and counts as a faithful translation. The generated documentation names
each omitted parameter and its TypeScript type. Arguments are positional, so
nothing can be passed after an omitted parameter: a later forwarded parameter,
fixed argument or fixed-arity rest parameter is rejected. To pass an optional
parameter, list it in `forwardedOptionalParameters`, along with every optional
parameter before it. Forwarding emits the native value-or-undefined type,
including undefined from the parameter's `?` syntax. It is appropriate when the
API treats explicit `undefined` like omission, as React's dependency argument
does; it does not preserve `arguments.length`. A rest parameter must be omitted
explicitly or projected to one or more named fixed-arity Lean binders through
`fixedRestParameters`. A method policy or reviewed protocol can mark an implementation declaration
`visibility: "private"`; public is the default. Private implementations remain
in the compiler inventory and must be reachable from a public API.
The existing `vir_js` attribute preserves its
validated signature for private imports, so compiled and live-snapshot packages
can use it without reopening source files. Visible declarations and raw externs
still receive typed analysis; packaging checks the target and compiled arity.
Parameter names
can be preserved or changed explicitly with `parameterRenames`. A literal
TypeScript parameter that the host supplies internally can be recorded in
`fixedArguments`; generation verifies both its name and exact literal value and
requires a justified exception.

A direct method mapping may set `receiverName` to preserve a concise Lean
binder such as `ctx`. Like accessor `receiverName` and setter `parameterName`,
this changes source spelling only; representation or modality differences still
require a justified exception.

Missing overload policies, changed overload layouts, unclassified rest parameters,
unknown parameter names, unjustified required-parameter omissions, and
unsupported parameter or result types fail generation.
TypeScript parameter names that collide with Lean keywords are rendered as
escaped Lean identifiers.

## Reviewed Protocol Operations

Some shipped targets intentionally have no one-to-one TypeScript declaration:
examples include retained Lean references, checked resource casts, selector
conveniences, and explicit React builder adapters. These are authored as structured
`generation.protocolOperations`, never as handwritten `@[vir_js]`
declarations. Protocol records carry their type parameters, complete Lean
types, representation, passing, retention, effect, target, and justification.
The generator emits them through the same declaration and modality pipeline.

Protocols and method policies may declare `proofParameters`, such as
`["Lean.Vir.React.Node.Shape α"]`, after their `typeParameters`. Each names a
Lean class applied to declared type parameters. Lean validates that these are
propositions; data-carrying instances are rejected. They constrain the public
signature without adding JavaScript arguments. See
[host boundary types](HOST_BINDINGS.md#lean-boundary-types).

Every protocol also declares exactly one `upstreamRelation`:

- `upstream-adapter` names the TypeScript member whose behavior it adapts;
- `vir-owned` records that no one-to-one upstream declaration exists;
- `local-contract` identifies an operation governed by a repository-local API;
- `unclassified` is temporary author debt and remains visible in the workbench.

Generation validates adapter member names against the configured TypeScript
descriptor and rejects relation kinds inconsistent with internal or local API
groups. The explorer reports each class separately, confirms upstream members
served by reviewed adapters, and reserves correspondence actions for genuinely
unclassified operations.

An `upstream-adapter` relation also records whether its behavior is
`semantics: "preserving"` or `semantics: "changing"`. These values answer a
different question from correspondence: naming an upstream member says what an
operation relates to, while semantic classification says whether the VIR
contract preserves or intentionally changes that member's observable behavior.

Operations that need repository-private teardown may additionally declare an
`activeEffect` role:

- `register` creates a teardown record for a timer, frame, dismissal layer or React root;
- `use` operates through an existing private record without replacing the
  public JavaScript value;
- `release` removes the record and performs the corresponding upstream
  cancellation or unmount.

These roles are declared policy, not mechanically verified provider behavior.
Passive JavaScript values and React hook/node values have no active-effect role;
JavaScript reachability and official React own their normal lifetime.

A protocol whose provider is one exact JavaScript access may declare it as
`access`, and the generator then emits that provider instead of a handwritten
one:

- `method` calls `member` on the first argument with the remaining arguments,
  optionally after string `leadingArguments` such as a context name, and with
  `spreadLast` spreading the final array argument;
- `get` reads `member` from the only argument;
- `new` constructs the named host constructor with every argument;
- `static` calls `owner.member` with every argument;
- `global` returns the named host global and throws when the host lacks it;
- `call-global` calls the named host global function with every argument;
- `brand` returns its only argument when a native getter accepts it and null
  otherwise. Only the generated casts described under
  [Checked Casts](#checked-casts) use it; configurations cannot declare it.

An access requires the `vir_js` marker, call retention for every argument, no
active effect, and a preserving or VIR-owned relation. For an upstream
adapter the accessed name must be the adapted member's name, so an access
cannot silently call a different member than the one its record names.

## Documentation Flow

The TypeScript compiler extracts declaration display text, JSDoc, source
locations, and documentation links into the descriptor. Generation copies
those fields into the operation record. Browser bindings are emitted by API
family with compact docstrings linking to their upstream declarations.
The explorer consumes the
same descriptor and operation record: it renders JSDoc paragraphs and links,
TypeScript and Lean code with language-aware token classes, and the exact
conversion policy that produced each generated declaration. No separate
handwritten method documentation database is involved.

The nominal view generator reads TypeScript inheritance from the pinned
declarations. It orders the unique constructor parent first, retains
the other parents as mixins, and reports overlapping inherited method names.

### Checked Casts

`generation.views.brands` lists the views that callers can narrow to with
`x.as? View`. Each entry names a getter, such as
`"HTMLCanvasElement": { "getter": "width" }`. A native getter throws for any
object without the class's internal slots, so it rejects objects that only
inherit the prototype and accepts values from other realms. `instanceof` does
neither.

The getter must be an attribute that the view or one of its included mixins
declares. Constants, `on*` handlers and methods are rejected. A mixin view has
no constructor, so its entry lists the including classes in `anyOf`, and the
list must match the declarations exactly. Choose a cheap attribute that browsers
have long shipped; a brand is a browser fact that TypeScript cannot confirm, so
the browser cast test checks every brand.

Each brand generates a VIR-owned protocol operation `browser.<view>.cast`, a
private `castRaw` import, and a `Js.Cast` instance. The operation's group is
the one whose upstream roots declare the view, and its target is named after
the group's target pattern for the view.

The explorer documents the generated operation's derived policy and provenance.
Provider behavior remains a separately tested runtime claim; it is never
promoted from provider-key presence.

## Exceptions

`generation.exceptions` is keyed by operation id (the host target for direct
operations). An exception must have
a non-empty `reason` and may override only the receiver, named argument role,
type or modalities, result ownership, or effect. A receiver may be projected
away only through an explicit `kind: "none"` exception. Unknown operation ids,
unknown generated argument names, unsupported fields, unsafe borrowed
lifetimes, and exceptions on immediate values are errors.

Exceptions are intended for bridge policy that TypeScript declarations do not
express, such as consuming a handle for a terminal operation. They are
not a place to restate ordinary profile defaults. The generated operation marks
every override and its reason, so review can distinguish inference from policy.
An exception's optional `semantics` field records whether the reviewed override
preserves upstream behavior or creates an explicit semantic adapter. Omitting
that field leaves the operation visibly unreviewed rather than inferring
faithfulness from its generated shape or provider presence.

## Authored And Generated Ownership

Authored configuration owns:

- the pinned declaration inputs and reviewed mappings (from which the selected
  member set is derived);
- correspondence among TypeScript operations, Lean names, and host targets;
- resource marker names and the named ABI profile;
- reviewed semantic policy for non-identity resource mappings and host-global
  receivers;
- documented semantic exceptions.

Generation owns:

- Lean parameter and result types;
- `@&` placement;
- receiver, argument, result, and effect modalities;
- generated Lean declarations;
- explorer explanations.

Structural records and broader union translations are unsupported. Generic
translation is limited to the selected relationships described above.
