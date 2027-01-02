# Generated Binding Modalities

The binding generator treats every shipped Lean host declaration as a
deterministic translation of three reviewed inputs:

```text
pinned TypeScript declaration
  + library ABI profile
  + named, justified exceptions
  = generated binding operation
  = Lean source + explorer explanation
```

This keeps TypeScript as the authority for API shape while making host ABI
choices explicit and reusable. For the overall pipeline, configuration schema,
explorer projections, and verification commands, see
[BINDING_TOOLING.md](BINDING_TOOLING.md).

## Semantics Fidelity

An upstream-backed binding preserves the selected operation's types, absence,
mutation, identity, errors, timing, and lifetime behavior. Explicitly named
conversions and adapters are classified separately. See
[HOST_BINDINGS.md](../reference/HOST_BINDINGS.md#semantic-fidelity) for the
runtime value and ownership contract; this guide specifies how generation
represents and checks that contract.

### Type Parameter Fidelity

Preserving upstream type relationships is a correctness requirement. A binding
must not invent polymorphism, erase a meaningful type parameter, or replace a
constraint with a caller-selected result type. For example, TypeScript's
`Array<T>` index signature returns `T` and `push` accepts `T` elements; a Lean
binding with an independent result or inserted-element parameter does not
preserve that contract. Heterogeneous arrays use a represented union or
explicit `Js.Any`, not implicit conversion to an unrelated concrete type.
Absence and out-of-bounds behavior remain separate obligations. The same rules
apply to tuple positions, generic callbacks, and state/action relationships:
unsupported generic translation must fail closed or remain a reported gap.

Agreement between configuration and generated Lean proves consistency, not
TypeScript conformance. Neither a `semantics: preserving` label nor a runtime
payload check proves static type-relationship soundness.

`scripts/bindings/js-value-type-relationships.mjs` performs a bounded
independent check before Lean emission: it reads the descriptor's upstream
`Array<T>` binder, numeric index signature, and `push(...items: T[]): number`
shape, and fails on missing provenance or unsupported upstream relationships
even if labeled `preserving` (mutation tests mutate both configured Lean types
and upstream descriptors):

- `Js.Array α` is invariant and indexed by the Lean element view (for example
  `Js.Array Js.String` or `Js.Array Js.Any`; Lean payloads require explicit
  `JSL` boxing). `Js.Array.push` selects the one-item arity of the variadic
  method.
- `Js.Array.get` follows TypeScript's **unchecked** `[n: number]: T`
  declaration: sparse holes and missing entries remain exact JavaScript
  `undefined`. It does not implement `noUncheckedIndexedAccess` or map
  `undefined` to `null`. Callers check bounds explicitly; numeric bounds alone
  do not detect sparse-array holes.
- `Js.Tuple2 α β` provides checked `first`/`second` projections returning `α`
  and `β` (with cross-type compile regressions). React's `StateTuple` and
  `ReducerTuple` aliases retain their position types (still authored, not
  inferred from React's TS overloads). `NodeList.toArray` preserves the element
  view from `Js.NodeList α` to `Js.Array α`.
- Generated polymorphic wrappers use `JsHandleView` for Lean-side conversion
  and call private imports with concrete resource signatures.
- For VIR-owned dynamic `Object.get`, the checker enforces an erased `Js.Any`
  result rather than a caller-chosen type parameter. `Js.String.fromAny` is
  closed (no type parameters, returns only `Js.String`). No generic narrowing
  from `Js.Any` to `Js α` or `JSL α` is supplied.

Other reviewed protocol operations do not yet have an independent generic
relationship check, and these checks do not prove all TypeScript semantics,
callback invocation, or provider behavior.

### Selected Promise Relationships

The Promise bindings select explicit subsets of the pinned TypeScript
declarations while keeping their generic results:

| Lean operation | Selected TypeScript relationship |
| --- | --- |
| `thenValue` | `Promise<A>.then<B>` with a callback returning `B` |
| `thenPromise` | `Promise<A>.then<B>` with a callback returning native `Promise<B>` (`PromiseLike<B>`) |
| `thenValueWithRejection` | `then<B, B>` with both handlers returning `B` (`B \| B` is `B`) |
| `catchValue` | `Promise<A>.catch<A>` with recovery returning `A` (`A \| A` is `A`) |
| `thenVoid`, `thenVoidWithRejection` | handlers returning `undefined`, represented by `Unit` |

`Js.Promise.catchVoid` specializes `catchValue` to a `Promise Undefined`
and a native callback returning `Unit`. A successful value passes through,
so a void recovery cannot be used on a promise of a different type.

`Js.Promise.then` and `Js.Promise.catch` are written in Lean on top of
these operations. `Js.Promise.CallbackResult` computes what the
callback's result resolves to: nested promises are followed, also inside
`Js.Nullable` and `Js.UndefinedOr`, and `Unit` becomes `Js.Undefined`. A type
variable or a base view such as `Js.ObjectRef` stands for itself, as in
TypeScript, so it must not hold a promise. `catch` keeps the promise's type and does not model `T | R`.

Every native rejection handler receives `Js.Any`: TypeScript's rejection `any` gives
no evidence for a concrete error or Lean payload type, so callers must narrow
explicitly.

The generator verifies the upstream `Promise` binder, method parameters and
defaults, handler inputs, `R | PromiseLike<R>` alternatives, and result union
before checking configured Lean types (backed by pinned TS compile tests,
descriptor/config mutation tests, and positive/negative Lean tests).
Callback-local generic binders remain unsupported rather than being erased to
outer parameters. Compatible interface merging that adds a default is allowed
in descriptors, but the selected Array/Promise checks reject defaults or
constraints outside their supported shapes.

These methods call native `.then`/`.catch` unchanged. **`thenValue` does not
exclude promises or thenables.** Native resolution recursively assimilates
returned thenables, including an ordinary object whose `then` property later
changes. Explicit TS generic instantiation also admits approximations (e.g.,
static `Promise<Promise<string>>` settling to a string at runtime); VIR
preserves the selected TS relationship rather than erasing every result or
claiming to repair upstream approximations.

Full overload inference, optional-handler breadth, distinct branch unions, and
general `PromiseLike`/`Awaited` translation remain unsupported. Preserving a
TS relationship does not prove actual settlement shape, foreign callback
behavior, or safe Lean heap recovery, and does not authorize unchecked `JSL`
recovery.

### Reported Contract Claims

Each generated operation records a contract claim separately from provider and
reachability evidence:

- `preserving`: preserves upstream-observable behavior (success and failure
  paths);
- `changing`: explicit semantic adapter;
- `unreviewed`: pending author work (never presented as faithful);
- `vir-owned` / `local-contract`: semantics do not come from an external
  upstream operation.

An unmodified single-signature TypeScript-derived operation without an
exception starts as `preserving`; the generator then folds in ABI-profile
receiver and resource-mapping facts (any changing fact turns the operation into
an adapter). Method policies that select an overload or alter exposed
parameters must set `semantics` and `reason` unless an operation exception
already supplies that review. Exceptions and `upstream-adapter` protocols
likewise set `preserving` or `changing`, or remain `unreviewed`. Provider
dispatch, retention, rollback, and cleanup remain separately trusted and
tested.

### Direct Value Rule

Generated `Js` bindings and ordinary constructors (`Headers.create`,
`URLSearchParams.create`, `FormData.create`, `Blob.create`, `fetch`) transport
exact upstream JavaScript values (or take zero arguments paired with native
mutators like `.append`/`.set`), never a VIR props, node, or Lean collection
wrapper. Builders and Lean→JS conversions carry explicit conversion names
(`ofString`, `ofBytes`, `ofArray`, `toJs`) and separate
classifications (see [CONTRIBUTING.md](../../CONTRIBUTING.md#api-changes)). An
immediate scalar resource mapping requires an upstream declaration in the
group's descriptor (`number` alias → `Float`; `boolean` alias → `Bool`).

## Separate Questions

Every operation answers five distinct axes rather than collapsing them into one
"ownership" label:

| Axis | Examples | Meaning |
| --- | --- | --- |
| Representation | `immediate`, `js-resource` | How a TypeScript value crosses the Lean/JS boundary. |
| Argument passing | `value`, `borrowed`, `owned`, `consumed` | Runtime argument mode (`value` for immediates; others for resources). |
| Bridge retention | `call`, `until-release`, `runtime` | Duration of the Lean-side ownership obligation in `retention` metadata, not native JS reachability. |
| Result ownership | `value`, `owned`, `borrowed` | Immediate result or which side owns the returned resource. |
| Effect | e.g. `dom` / `DomM` | Lean host-effect carrier wrapping the result. |

A borrowed Lean handle cannot have bridge retention beyond `call` (rejected by
generation). This does **not** forbid the host from retaining the exact JS
payload after the call (for instance React effect callbacks/dependency arrays
or subscription listeners); those follow native JS reachability, and converted
Lean callbacks retain their closure roots per
[Lean-backed JavaScript values](../reference/HOST_BINDINGS.md#lean-backed-javascript-values).
Neither `borrowed/call` nor dropping a Lean handle revokes those host
references.

These modes are runtime/ABI policy, not an affine Lean type system. `@&` marks
borrowed arguments for Lean's calling convention and does not prevent Lean
aliases. `consumed` marks a terminal operation that takes the Lean argument and
may terminate associated private effect state; it does not revoke ordinary JS
aliases or make reuse unrepresentable in Lean.

## ABI Profile

Each library declares `generation.abiProfile` in `Vir/**/*.bindings.json`. The
browser profile currently specifies:

- every `Js` resource transports the exact JS value (no public host wrappers or
  payload envelopes);
- `string` → `Lean.Vir.Js.String`; `void` → immediate `Unit`; nullable
  resources → `Lean.Vir.Js.Nullable`;
- ordinary resource arguments and instance receivers are borrowed for `call`;
  resource results are `owned`;
- operations run in `DomM`;
- `Document`, `Console`, and `Element` are explicit borrowed receivers
  (separate VIR-owned `current` operations expose host globals where needed).

Config format v2 makes semantic policy explicit: only exact identical phantom
marker names may use the short string form; nominal resources set
`representation: "view"`; qualified/renamed Lean types and every host-global
receiver choice must carry `semantics` plus `reason` so widened markers or
omitted receivers cannot be silently promoted to faithful.

| TypeScript position | Generated rule |
| --- | --- |
| `string` argument | `@& Lean.Vir.Js.String`, retained for `call` |
| `string` result | `Lean.Vir.Js.String`, `owned` result |
| `string \| null` argument | `@& Lean.Vir.Js.Nullable Lean.Vir.Js.String`, retained for `call` |
| instance receiver | profiled resource marker with receiver passing/lifetime |
| configured host-global receiver | no Lean receiver argument |
| `void` result | `Unit` |

Unsupported TypeScript shapes fail generation rather than becoming opaque Lean
types. Descriptors distinguish `null`, `undefined`, and nullish absence:
`Lean.Vir.Js.Nullable` represents `T | null`; `Lean.Vir.Js.UndefinedOr`
represents `T | undefined` when the profile opts in via
`resource.undefinedOrConstructor`. An absent number or boolean keeps the
JavaScript value, so `number | null` is `Lean.Vir.Js.Nullable (Lean.Vir.Js Float)`.
Nullish unions (`T | null | undefined`) and optional properties remain rejected.

## Property Selection

Writable properties have independent `get` and `set` operations. Shipping only
one direction requires an explicit `{ "missing": true, "note": "..." }` mapping
for the other (silently dropping it fails generation). Accessor mappings may
set `receiverName` and setter `parameterName` for Lean binder spelling without
creating a semantic exception; type or modality differences still require
`generation.exceptions`.

## Unions

A union without null or undefined becomes an opaque view listed in
`generation.views.unions`. Name its TypeScript `declaration`, which is a type
alias (`CanvasImageSource`), a property (`HTMLElement.hidden`) or a method
parameter (`ParentNode.replaceChildren.nodes`), and list its `arms`:

```json
"CanvasStyle": {
  "declaration": "CanvasFillStrokeStyles.fillStyle",
  "arms": ["string", "CanvasGradient", "CanvasPattern"]
}
```

Generation fails if the arms differ from the declaration, repeat, or match
another configured union. Each arm gets a `Coe`
into the view that keeps the exact JavaScript value. A quoted literal arm, such
as `'until-found'`, gets a definition instead (`HiddenState.untilFound`). `as?`
narrows the view to any type with a `Js.Cast` instance. Every member with exactly
these arms then uses the view, with no `generation.exceptions` entry. A member
typed by an alias name, such as `CanvasImageSource`, also needs that name in
`generation.resources`. Matching compares the types as written in the member, so
one that reaches an arm through another alias, or lists only string literals,
fails generation, as do other unions. A union view cannot take the name of a
different TypeScript type, and no type parameter can share a name with the view
or an arm. Only the resource of the same name can use the view.

Do not add a coercion between `Js.Array` types. The array is mutable, so an
element written through one type could be read back as the other. A binding that
only reads a list takes `Js.Array α` with an evidence class in its
`proofParameters`, as `replaceChildren` does with `NodeOrText.Item α`. Base that
class on `Js.Extends`, which is generated from the TypeScript `extends` clauses.
A `Coe` instance is not enough, because it can return another value.

### String choices

A union of string literals becomes a view of `Js.String` with a constant for each
choice. List its TypeScript alias in `generation.views.stringEnums`.
`RequestCredentials` gives `.include`, `.omit` and `.sameOrigin`, and the empty
string gives `.empty`. A value is the JavaScript string itself, so passing or reading
one converts nothing. As in TypeScript, the type is not checked at run time.

### Option objects

List an interface that programs fill in, such as `RequestInit`, in
`generation.objects.interfaces`. It becomes a `js_object` type with the same property
names, so `js%{ method := .post }` creates one and Lean checks it. List a parent before
the interfaces that extend it. A property gets its type automatically if TypeScript
declares a primitive, a string enum, or an object view. Any other property needs an entry
in `generation.objects.properties` with a `reason`, and either the Lean `type` or
`"omit": true` if it is optional. The type needs a `Js.Property` instance. In a TypeScript
upgrade, a new property without an automatic type fails generation until it is reviewed.

For a parameter that takes the object, name it in the method's `optionalParameters` and map
the interface in `generation.resources`. `element.focus` then calls JavaScript without an
argument, and `element.focus (← js%{ preventScroll := true })` passes the object unchanged.

## Tag names

`generation.views.tagNames` generates one Lean class per TypeScript tag name map,
such as `"HTMLTag": "HTMLElementTagNameMap"`, with one instance per tag. A tag
whose interface has no entry in `views.brands` uses its closest base class that
has one, because `createElement`, `querySelector`, `querySelectorAll` and `closest` check every
element they type. To give a tag its own view, follow `HTMLDivElement`:

- In `Vir/Browser.bindings.json`, add the interface to `views.objects` and
  `views.brands`. In one API group, add it to `upstream.roots` and add its target
  pattern, such as `browser.htmlDivElement.*`.
- In `web/src/host/vir-dom-host-bindings.js`, add the target prefix to the
  element providers.

## Event names

`generation.views.eventNames` combines TypeScript's event maps into one Lean class
with one instance per event name. As with tag names, an event uses its closest
base class in `views.brands`. An event with no such class below `Event` gets no
instance, so its listener receives an `Event`. Generation fails if two maps give a
name different types. Add an override to choose a base class for such a name, or for
an event that browsers also deliver with a less specific type, and give the reason.

`UIEvent` has no brand on purpose: scripts often dispatch `new Event("resize")`,
which a check would reject.

## Method Selection

Uniquely signed methods need no `generation.methodPolicies` entry. A policy
records only choices not inferable from the declaration:

```json
"methodPolicies": {
  "CanvasRenderingContext2D.fill": {
    "signature": 0,
    "semantics": "preserving",
    "optionalParameters": ["fillRule"],
    "reason": "Fills the current path, with the nonzero rule by default."
  },
  "Element.querySelector": {
    "signature": 4
  }
}
```

(In `Vir/Browser.bindings.json`, `Element.querySelector` omits `semantics` and
`reason` in `methodPolicies` because its matching `generation.exceptions` entry
supplies them.)

Rules for method policies:

- **Overloads:** an integer `signature` selects a zero-based overload. Missing
  overload policies or changed overload layouts fail generation.
- **Offered optionals:** parameters in `optionalParameters` (or a protocol
  argument with `"optional": true`) become Lean arguments of type `Option T`
  that default to `none`. JavaScript receives exactly the arguments given:
  `ctx.fill` calls `fill()`, and `ctx.fill .evenodd` calls `fill("evenodd")`.
  Each argument count has its own private host function, such as
  `browser.canvas2d.fillWithFillRule`. To preserve published names, list
  `hostTargets` from shortest to longest. For example, `History.go` lists
  `goWithoutDelta` first because `go` already takes a delta. Each target must
  share the primary prefix and end in one Lean identifier. The generator
  resolves these names once into immutable `calls` on the public operation.
  Lean declarations, JavaScript forwards and the explorer use the same
  argument lists. Method receivers stay on the operation.
  An offered parameter can be absent, so fixed literals must come before it.
  For an offered string enum, the wrapper converts the selected value to a
  `Js.String`. A type override must preserve this raw string handle.
  Passing only a later argument passes `undefined` for the earlier ones, so an
  optional number or Boolean cannot come before another optional parameter.
- **Omitted optionals:** optional parameters that are neither offered, forwarded
  nor fixed are omitted by default—the generated call stops before the first of
  them, exactly like a shorter JS call so the host applies its default.
  Omission requires no policy, counts as faithful, and emits docstrings naming
  each omitted parameter and its TypeScript type. Because arguments are
  positional, passing anything after an omitted parameter (a later forwarded
  parameter, fixed argument, or fixed-arity rest parameter) is rejected.
- **Forwarding optionals:** list parameters in `forwardedOptionalParameters`
  along with every preceding optional parameter. Forwarding emits the native
  value-or-undefined type (`?` includes `undefined`). Use it only when the API
  treats explicit `undefined` like omission (such as React's dependency array);
  it does not preserve `arguments.length`.
- **Discarded results:** set `discardResult` for a method that TypeScript declares
  `void` but that some browsers answer with a promise, such as
  `Element.scrollIntoView`. The host call then returns nothing. Without it, VIR
  rejects the promise, because a `Unit` result must be ready at once. The Lean
  result must be an immediate `Unit`. An exception thrown by the call still
  reaches Lean.
- **Required parameters, rest parameters, and literals:** omitting a required
  parameter requires `omittedRequiredParameters` plus a justified exception.
  Rest parameters must be omitted explicitly or projected via
  `fixedRestParameters`. Host-supplied literal arguments use `fixedArguments`
  (verified against the parameter name and exact literal value, requiring a
  justified exception).
- **Review metadata:** overload selection, rest-parameter omission, optional
  forwarding, fixed arguments, and parameter projection must carry `semantics`
  and `reason` when no operation exception supplies them.
- **Spelling & visibility:** `receiverName` and `parameterRenames` change
  source spelling only (TS names colliding with Lean keywords are escaped).
  Setting `visibility: "private"` emits a private `@[vir_js]` implementation
  declaration (default is public) that still retains its validated signature
  in compiled/live packages and must remain reachable from a public API.

## Reviewed Protocol Operations

Targets without a one-to-one TypeScript declaration (retained Lean references,
checked casts, selector conveniences, React builder adapters) are declared in
`generation.protocolOperations`, never as handwritten `@[vir_js]` declarations.
Each record specifies type parameters, Lean types, modalities, effect, target,
and justification.

Protocols and method policies may declare `proofParameters` (e.g.,
`["Lean.Vir.React.Node.Shape α"]`) after `typeParameters`. Lean verifies these
are propositions (data-carrying instances fail); they constrain the public
signature without adding JS arguments (see
[host boundary types](../reference/HOST_BINDINGS.md#lean-boundary-types)).

Every protocol declares exactly one `upstreamRelation`:

- `upstream-adapter`: names a validated TS member and sets `semantics` to
  `preserving` or `changing`;
- `vir-owned`: no one-to-one upstream declaration exists;
- `local-contract`: governed by a repository-local `.contract.d.ts` member;
- `unclassified`: temporary author debt surfaced in author actions.

Operations managing repository-private teardown may declare an `activeEffect`
role (`register`, `use`, or `release`) for timers, animation frames, dismissal
layers, or React roots. Passive JS values and React hooks/nodes have no
active-effect role. These roles are declared policy, not mechanically verified
provider behavior.

Protocols whose provider is one exact JS access may declare `access` so
`provider-forwards.mjs` emits the provider automatically:

- `method`: calls `member` on arg 0 with remaining args (optional string
  `leadingArguments`, optional `spreadLast`);
- `get`: reads `member` from the sole argument;
- `new`: constructs the named host constructor;
- `static`: calls `owner.member`;
- `global`: returns the named host global (throwing if missing);
- `call-global`: invokes the named host global function;
- `brand`: returns a Boolean indicating whether a native getter accepts its argument
  (internal to generated [Checked Casts](#checked-casts); not directly
  configurable).

An `access` requires the `vir_js` marker, `call` retention for every argument,
no active effect, and a `preserving` or `vir-owned` relation; for an
`upstream-adapter`, the accessed name must match the adapted member name.

## Documentation Flow and Checked Casts

The TypeScript compiler extracts display text, JSDoc, source locations, and
links into the descriptor; generation propagates them into browser docstrings
and explorer cards (no handwritten method docs database). The nominal view
generator reads TS inheritance, orders the unique constructor parent first,
retains other parents as mixins, and reports overlapping inherited methods.

### Checked Casts

`generation.views.brands` lists views supporting `x.as? View` narrowing, each
naming a getter such as `"HTMLCanvasElement": { "getter": "width" }`. A native
getter throws unless the object carries the class's internal slots—rejecting
prototype-only fakes and accepting cross-realm instances, neither of which
`instanceof` handles.

- The getter must be an attribute declared by the view or an included mixin
  (constants, `on*` handlers, and methods are rejected).
- Mixin views have no constructor and instead declare `anyOf`, which must match
  the including classes in the pinned declarations exactly.
- Pick a cheap, widely shipped attribute; browser cast tests verify every brand
  at runtime because TypeScript cannot confirm browser internal slots.
- Each brand generates a private Boolean import `browser.<view>.hasBrand`.
  `Js.Cast.ofPredicate` reuses the original handle on success, avoiding an
  extra handle round-trip and the host's thenable check on the returned value.

## Binding overrides

`generation.exceptions` is keyed by operation ID (host target for direct
operations), requires a non-empty `reason`, and may override only receiver
(`kind: "none"` to project away a receiver), named argument role/type/modality,
result ownership, or effect. Unknown IDs/arguments, unsupported fields, unsafe
borrowed lifetimes, and exceptions on immediates fail generation.

Use overrides for bridge policy TypeScript cannot express (such as `consumed`
terminal handles). Omitting the optional `semantics` field leaves the operation
visibly `unreviewed`.

## Documented Throws

Lean can catch the throw of any effectful binding
([JS_EXCEPTIONS.md](../guides/JS_EXCEPTIONS.md)). `generation.throws`
documents known failures by host target. These entries leave the binding
and its behavior unchanged.

- `failure` completes the sentence "Throws …" in the Lean documentation. It
  includes any change the member makes before it throws.
- `names` lists the error `name` values the member can throw. The Chromium
  check `smokeBrowserDocumentedThrows` exercises every documented target and
  checks the thrown name against that target's list. It triggers one
  representative failure per target. It does not exercise every listed name.

Entries for unknown targets, casts or pure bindings fail generation. Most
bindings have no entry: the list covers the failures reviewed so far, not every
throw.

## Authored vs. Generated Ownership

- **Authored config owns:** pinned declarations, reviewed mappings (from which
  the selected member set is derived), TS ↔ Lean ↔ target correspondence,
  resource marker names and ABI profile, semantic policy for non-identity
  mappings/host globals, and documented exceptions.
- **Generation owns:** Lean parameter/result types, `@&` placement,
  receiver/argument/result/effect modalities, checked-in `Generated*.lean` and
  generated JS providers, and explorer explanations.

Structural records, broader unions, and general generic translation remain
unsupported.
