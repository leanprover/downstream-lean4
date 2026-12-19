# Upstream Interpreter Boundary

VIR runs Lean's real IR interpreter in `wasm32-wasip1` over package-owned
`Lean.IR.Decl` objects. This guide owns the native calling, declaration-provider
and interpreter lifecycle contracts. [HOST_BINDINGS.md](HOST_BINDINGS.md) owns
JavaScript identity and foreign-value lifetime; [OBJECT_ABI.md](OBJECT_ABI.md)
owns the object-helper interface.

## Boundary and provenance

VIR compiles the unmodified `third_party/lean4-src/src/library/ir_interpreter.cpp`
against the pinned Lean headers. [The local shim](../../wasm/upstream_shim/README.md)
supplies WASI policy and stubs for unsupported operations.

The build selects upstream runtime, utility and kernel sources plus pinned
stage0 C modules from
[`native-support-sources.txt`](../../wasm/upstream_shim/native-support-sources.txt).
The [build script](../../scripts/build-upstream-probe.sh) owns that source selection.
Its generated `lean/config.h` leaves `LEAN_MIMALLOC` disabled because the pinned
source checkout lacks vendored mimalloc sources for a WASI rebuild; Lean's
ordinary allocator is used. The `githash.h` overlay records the source commit,
and `LEAN_BUILD_TYPE` is supplied to the platform implementation.

Pinned stage0 `Init/Prelude.c` supplies the `Name` constructors. The build
generates the `Level` and `Expr` constructor providers from matching Lean
sources with the active compiler so derived identifier hashes match native
Lean. Upstream `expr.cpp` and `level.cpp` supply the cached-data primitives.
Linker garbage collection retains the dependency closure. The shim delegates
hashes, flags and ownership to those providers. `npm run test:constructor-providers`
compares native Lean and Wasm metadata and ownership, including large Nat values.
When Lean provides `Init.Data.Nat.BigRuntime`, the build also compiles that
module from source so its exported symbols match the selected runtime.

Pinned stage0 `Lean/ConstMap.c` and `Lean/ConstTrie.c` and upstream
`const_cache.cpp` supply imported constant-entry lookup. The global lookup table
accounts for 1 MiB of zero-filled storage in the default 4 MiB initial Wasm
memory per instance. The native registry exposes the constant-entry lookup
alone. The shim's imported-module lookup (`lean_get_imported_decl_module` on
4.37, or `lean_ir_get_module_name_at` on 4.38+) returns
`Name.anonymous` for the empty interpreter environment used by package
sessions, and rejects any other environment.

The [interpreter ABI check](../../scripts/native/interpreter-abi.mjs) reads
the selected interpreter's declarations. It recognizes the legacy lookup
hooks and the module-index lookup hooks, checks every declared object argument
in each group for consistent ownership, and derives the module-index and
Float-conversion flags. Missing, duplicate, mixed or unrecognized declarations
stop the build. Ownership is inferred from the declaration spelling: `object *`,
`obj_arg` and `lean_obj_arg` are treated as owned, while `b_obj_arg` and
`b_lean_obj_arg` are treated as borrowed. The constructor-provider test checks
that the shim follows those inferred flags at runtime. It does not independently
verify that upstream call sites honor the declaration annotations, so a mismatch
in upstream could still cause a leak or over-release.
The shim consumes owned references and retains borrowed values when passing
them to owning C++ wrappers. Boxed Float conversions always consume their Nat.
When upstream `object.cpp` includes `runtime/uv/event_loop.h` without a WASI
guard and routes panics through `exit_without_finalization`/`lean_io_exit`
(Lean 4.38+, `lean4#16701`), the build generates a declaration-only
`event_loop.h` overlay so unreferenced libuv hooks remain dead-stripped (and any
unexpected retention fails strict linking) while `io_stubs.cpp` supplies the
two WASI exit hooks.

Typed expressions use packed binder/let metadata. The raw bound-variable
constructor rejects indices above `1048574` before the kernel's fatal range
check; the JavaScript adapter validates the same limit.

Native lookup is closed. `dlsym` accepts the native registry and the fixed host
dispatch entry points. An `@[extern]` declaration alone
does not prove provider availability. Project providers extend this static
selection through [CLIENT_NATIVE_EXTERNS.md](CLIENT_NATIVE_EXTERNS.md), using the
same manifest for package native-over-fallback selection and the Wasm build.

## Monotonic time

`IO.monoNanosNow` and `IO.monoMsNow` read WASI Preview 1's
`CLOCK_MONOTONIC`. The JavaScript runtime converts each `performance.now()`
sample from milliseconds to integer nanoseconds and clamps clock regressions
within the Wasm instance. Lean receives an exact `Nat` in the requested unit.
The host timer's resolution applies to both results. Use differences within
an instance for elapsed time. The default WASI import rejects other clock IDs.

## Native floating-point math

Use Lean's ordinary `Float` and `Float32` operations, not a VIR-specific math
facade. For example, an exported exponential needs no custom host provider:

```lean
module
public import Init.Data.Float
public meta import Vir.Attributes
public section

@[vir_export] def exponential (x : Float) : Float := x.exp
```

The [native catalog](../../Vir/Compiler/NativeExterns.lean) selects the supported
operations; transporting a numeric type does not imply support for every
upstream function on that type. New catalog entries require matching runtime
bytes, not just updated Lean sources. Scalar math uses Lean's native providers
and linked libm; finite transcendental results are not promised bit-identical
across different libm implementations. `fma` uses fused rounding, and
`Float.round`/`Float32.round` round halfway cases away from zero, unlike
JavaScript's `Math.round` for negative halfway cases. See
[numeric transport](../guides/JS_API.md#calls-and-manifest) for the
JavaScript boundary.

`Float.minimum` and `Float.maximum` use Lean's IEEE-754 providers, including
NaN propagation from either operand. Minimum prefers negative zero; maximum
prefers positive zero. The ordinary `min` and `max` instances use these same
operations in Lean 4.36.

## Native boxed wrappers

[`NativeExternSpec`](../../Vir/Compiler/NativeExterns.lean) stores VIR policy:
declaration name, wrapper selection, explicit closure dependencies and an optional
provider-symbol override. Its resolver obtains parameter IR types, borrow bits
and result IR type from `Lean.IR.findEnvDecl`, and the C symbol from
`Lean.getExternNameFor` unless explicitly overridden. Package generation, wrapper
generation, surface analysis and catalog validation consume this resolved
metadata. Provider selection remains VIR policy, not a compiler-metadata inference.

The upstream interpreter invokes native functions through homogeneous boxed
calls. Lean's normal `_boxed` declarations, with native `___boxed` symbols,
perform scalar conversion and reference-count operations inferred by LCNF.
Set `generateBoxedWrapper := true` when that compiler output is sufficient.
The generator emits selected raw Lean bodies when available; imported
implementation closures available only in compiled upstream output use the
listed stage0 providers. Canonical inline runtime operations can likewise be
materialized by generated adapters without a new shim provider.

`ByteArray.usize`, `ByteArray.uset`, `ByteArray.beq`, `Float.toUInt8` and
`Float.toInt64` use compiler-generated boxed adapters over Lean's runtime
providers. Float-to-integer conversion truncates toward zero and saturates at
the target range; NaN converts to zero. `ByteArray.uset` retains Lean's
copy-on-write behavior and takes a wasm32 `USize` index.

`Char.ofNatAux` uses the separate lookup stem `l_Char_ofNatAux` and Lean's
compiler-generated two-argument boxed wrapper. Its raw provider,
`lean_uint32_of_nat`, is shared with `UInt32.ofNat`, but the character
constructor has an extra erased-proof argument. A separate lookup entry
preserves that call shape while using the original conversion provider.

Local behavior belongs in raw providers. The three handwritten boxed ownership
exceptions are `Array.ugetBorrowed`, `Array.getInternalBorrowed` and
`Array.get!InternalBorrowed`. In
[`native_symbols.cpp`](../../wasm/upstream_shim/runtime/native_symbols.cpp), they
consume temporary input references retained by the interpreter and return the
raw borrowed result. The calling IR also treats that result as borrowed;
adding a result retain or substituting an owned getter would leak.
The native-wrapper inventory enforces this explicit exception set.

A shared raw symbol does not establish an interchangeable boxed ABI. For example,
`UInt8.ofNatLT` needs its own lookup stem despite sharing `lean_uint8_of_nat`
with `UInt8.ofNat`; its proof argument changes the call shape.
`String.Pos.set`, `String.Pos.Raw.set` and `String.set` also have distinct stems
for different boxed arities over one raw helper. Package calls preserve
irrelevant arguments, so proof-bearing operations require an independently
checked interpreter/wrapper match. Registration and successful linking alone
are insufficient; remaining unsupported cases are listed below.

Native constants use symbol addresses, not boxed nullary function calls.
For example, `ByteArray.empty` is registered as `l_ByteArray_empty`, initialized
once and marked persistent by the interpreter bridge.

The build prelinks local exceptions, generated adapters and pinned stage0
support in that precedence order. Only this relocatable bundle allows duplicate
definitions. An `llvm-nm` audit rejects collisions outside the explicit
local/generated symbol set.

The relocatable bundle and both Wasm outputs (diagnostic and strict) treat
linker warnings as errors. Otherwise `wasm-ld` can replace a call with a trap
when the caller and provider disagree on a function signature. A later link
cannot recover that mismatch.
Ownership annotations disappear during compilation, so they still need the
separate interpreter declaration check.

## Real IR and declaration lookup

`lean_ir_find_env_decl` (plus `lean_ir_find_env_decl_in` on 4.38+) and
`lean_ir_find_env_decl_boxed` (`lean_ir_find_env_decl_boxed_at` on 4.38+)
delegate to [`package/decl_provider.h`](../../wasm/upstream_shim/package/decl_provider.h).
Boxed lookups always return `Option Decl`; `lean_ir_find_env_decl` returns
`Option Decl` on 4.37, while `lean_ir_find_env_decl` and
`lean_ir_find_env_decl_in` return `Option (Decl × Nat)` with module `0` on
4.38+ in Lean's actual constructor layout:

- `Fun`/`Extern` declarations carry the real names, parameters, result type and
  body. Unused function metadata is reconstructed as `none`, and extern
  attributes as an empty array.
- Bodies, expressions and alternatives use upstream constructors; the codec
  covers their current constructor set. Variables are constructor-backed,
  erased arguments scalar, and arrays are Lean arrays rather than C arrays.
- Scalar IR types are decoded directly. `IRType.struct` and `IRType.union`
  remain explicit package-generation errors.

[IRPKG_FORMAT.md](IRPKG_FORMAT.md) owns the wire tags and layouts.
[GENERATE_PACKAGE.md](GENERATE_PACKAGE.md) owns closure extraction and
compiled/live module inputs. The browser reconstructs
selected declarations from packages; it does not load raw Lean module artifacts
or construct a normal compiler `Environment`.

The decoder owns every materialized object. IR builder helpers consume owned
children, and the decoded-package owner releases declarations, names,
initializer mappings, host imports and export summaries on failure or clear.
Binary fields are read into named locals before constructor calls, so decoding
does not depend on C++ argument evaluation order.

The package provider indexes full declaration names and boxed base names with
package-owned `lean::name_hash_map` tables. Names retain Lean's normal hashes;
the indices refer to stable declaration slots rather than owning a second set of
declarations. Clearing a package releases the indices before their declarations.

VIR does not substitute the upstream environment-backed lookup directly:
`Lean.IR.declMapExt` requires a valid compiler environment, module ownership and
environment-extension initialization. A map of decoded declarations alone does
not provide those facilities or the separate initializer/native-symbol policy.
The local provider keeps that compiler closure out of declaration-only execution.

## Package instance lifecycle

Upstream has instance-wide native-symbol/initialized-global caches and
per-interpreter declaration/evaluated-nullary caches. VIR keeps one interpreter
session per loaded package set. Initializers, named calls and JavaScript-entered
Lean callbacks share its declaration and lazy nullary caches, including
`@[implemented_by]` closures. Initializers retain their explicit metadata and
use upstream `interpreter::run_init` within that session.

Supported package execution uses a fixed environment/options pair. Entry with
a foreign active interpreter or a pending reset fails before evaluation;
owned arguments are consumed once. Reset during an active entry is deferred
until the outer entry unwinds. Arbitrary foreign captured closures supplied by
raw native callers are outside this contract; upstream's captured-context
selection remains unchanged.

The session adapter includes the pinned interpreter implementation unchanged
because its class is implementation-private. It discards the session on caught
evaluation exceptions rather than reusing possibly unwound private stacks. The
browser build has no Wasm exception handling, so no exception is caught there:
`runtime/trap_diagnostics.cpp` records the exception text in fixed storage and
traps, and the SDK reports that text as the retired instance's failure.
Beginning or clearing a package set destroys the session before releasing its
package-owned declarations.

Each package generation uses a fresh `WebAssembly.Instance`; the compiled
`WebAssembly.Module` may be reused. A factory creates and validates a candidate
runtime before returning it. Candidate failure disposes that candidate and does
not affect an already-owned generation. Old pointers, closure roots and
package-local slots never cross between runtimes. Callers select the new
generation and explicitly dispose the old one when its callbacks and resources
should become invalid. See [runtime generations](../guides/JS_API.md#runtime-generations)
and [cleanup rules](HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal).

For resource-backed loading, the loader checks resource compatibility 24 before
creating the instance. The package-set transaction inside the fresh instance is:

1. `vir_begin_ir_package_set` clears candidate state.
2. `vir_append_ir_package` validates each format-14 member and retains its
   declaration payloads. It decodes the intern tables, extern signatures and
   call metadata eagerly. Duplicate declarations, initializer globals, host
   imports and export summaries are rejected before append.
3. `vir_prepare_ir_package_set` builds aggregate indices and resolves each public
   export against all appended declarations without running user initializers.
   Missing declarations and required boxed wrappers are rejected here. Call slots
   are opaque, package-local handles for these resolved exports. The final root
   member supplies the manifest and export summaries.
4. JavaScript validates the manifest's format/member/target invariants and calls
   `vir_validate_package_contract` before installing its host-import manifest.
   That check compares ordered binary export/host-import fields with one manifest
   projection.
5. `vir_finish_ir_package_set` runs the initializer table through the package
   interpreter's upstream `run_init`
   once for a successful set. Generated descriptors order members dependency-first,
   with each member retaining its owning initializer metadata.

The interpreter decodes and caches each function payload when it first looks up
that declaration. This also applies to lookups by initializers. A malformed
reached payload raises a declaration diagnostic and retires the Wasm instance.

Preparation also rejects an extern declaration that this runtime cannot resolve
through its native registry or the package set's host imports, naming the
declaration, instead of trapping when the interpreter first calls it.
The JS loader aborts staged state on decode, preparation or manifest failure
before initialization. Failure after initialization begins retires the instance.
Manifest checksums detect corruption but do not prove agreement with binary call
tables; the contract comparison is separately required. Runtime ABI 5 rejects
Wasm without `vir_validate_package_contract`, rather than skipping validation.
Use JavaScript and Wasm from the same VIR revision/build. Users must refresh their
build setup and deployed assets after updating VIR; mixed revisions are unsupported
even when instantiation succeeds. See [matching runtime assets](../guides/JS_API.md#matching-runtime-assets).
The check does not authenticate a
package or prove that its IR implements its interface types; see the
[format contract](IRPKG_FORMAT.md#section-directory).

The raw loader exports are trusted primitives for matching hosts, not an
independent manifest validator. The supported JS loader checks member order and
schema, compares the manifest with binary tables, and installs host bindings
before finish. The standalone benchmark uses its build-time generated package
and export indices. Raw callers must establish those same preconditions for
their inputs; they must not reset a package while calls or retained roots are
live, or invoke lifecycle operations from an initializer.

Under runtime ABI 5, begin/append/prepare/finish return `1` on success and `0` on
failure. `vir_package_decl_count` reports the count separately. A package set
must contain at least one member, but a well-formed member or entire set may
contain zero declarations. Query the root manifest after preparation and the
final count after successful finish. Returned string pointers are borrowed and
must be copied before another loader operation can invalidate them.

The provider has one state owner and phases idle, appending, prepared,
initializing, ready, failed and retired. A failed append leaves previously
staged members intact; failed index/export resolution during preparation
requires abort or begin before appending again. Preparing before any member is
appended leaves the transaction open.

Any initializer failure retires the generation. The native provider preserves
its records/session and forbids begin/abort from reopening it; the SDK latches
failure and blocks subsequent calls, callbacks, handles and installations.
Persistent initialized values and escaped opaque handles are therefore never
accepted by another installation on the same instance. No cache clearing is
claimed to roll back initializer effects. Recovery uses a new factory instance,
which may share the compiled module. Ordinary IO call errors retain initialized
globals and leave a healthy installed instance reusable.

Invalid or repeated transitions return failure without changing state, so a
repeated finish neither reruns initializers nor unloads a ready package. Before
initialization, abort is idempotent and preserves the last diagnostic; begin
clears it and starts a fresh transaction. A retired instance stays retired.

Rollback protects staged provider state and candidate construction. It cannot undo arbitrary
external effects, such as console output or unmanaged DOM mutation performed by
an initializer before a later initializer fails. Browser activity should use
reached `@[vir_startup]` entries and managed host resources so candidate disposal
can release it.

Manifest export indices belong to the root manifest. Individual member unload,
version solving, remote resolution and hot replacement of one member are not
implemented; each runtime installs one complete set.

## Package call ABI

JavaScript maps `entry`, `id` and `jsName` to a manifest export, then resolves
its zero-based array index with `vir_resolve_call_export`. The provider matches
structurally decoded names and prefers the packaged boxed declaration when
present. The result is a package-local, 1-based slot; `0` means failure.
Repeated calls use `vir_call_resolved_objects(slot, argv, argc)`, without reparsing
a display name.

Manifest 9 uses canonical structural `nameKey` values for binary agreement and
native registry lookup. Human-readable names remain aliases. Runtime ABI 5
requires matching JavaScript and Wasm artifacts, and its package contract uses
the manifest-9 structural identity directly. The loader has no legacy
display-name comparison path.

The call requires a package-owned summary specifying argument count, effect
handling and boxed wasm32 boundary requirements. It consumes owned argument
objects after accepting the argument array and returns one owned object on
success or `0` on a reported call failure. A base declaration may be used without
a packaged `_boxed` declaration only when its signature does not require that
boxed boundary. IO calls supply the world token and unwrap the successful IO
result; an IO error is reported as call failure. Read `vir_call_error` only when
the call returns `0`: a successful outer call can retain a diagnostic from a
caught nested failure.

These entry points do not use upstream `interpreter::run_main`. That unlinked
command-line path needs `lean_io_result_show_error`, which the shim does not
provide; enabling it would require an explicit error-display implementation.

JavaScript drives construction and inspection through `vir_obj_*`, and releases
temporary arguments/results on its success and failure paths. Supported
structural values, resources, callbacks and effectful calls all use this object
lane. There is no JavaScript value byte-payload fallback; binary package call
summaries are metadata, not a value codec.

[OBJECT_ABI.md](OBJECT_ABI.md#export-surface) specifies each helper's consuming,
owned-result or borrowed-view behavior. In particular, string/byte-array views
must be read before their object is released, and decimal scratch data before
the next decimal inspection. Matching JavaScript and Wasm builds use these
exports, package slots, closure roots, `env.vir_js_call_objects` and
`env.vir_js_uncaught` internally. They are outside the public JavaScript API.

## Host imports and reentrant callbacks

During preparation, each `@[vir_js]` extern is replaced by an IR function.
The function calls a fixed dispatcher, `vir_js_dispatch_0` through
`vir_js_dispatch_15`, with its unsigned 32-bit slot and up to 15 JavaScript
value arguments. Slots follow the aggregate load order across package members.
The erased parameter prefix and the IO world token occupy IR parameters
outside that limit. Preparation checks arity and the matching extern declaration
before initialization. Structural name keys
identify declarations and the stored display names appear in diagnostics.
Preparation chooses a block of synthetic numeric Lean names disjoint from all
loaded declarations and boxed bases. Only installed dispatchers resolve to the
fixed allowlisted C symbols. Package extern admission checks the native
registry after host import wrappers are installed.

The wrapper boxes scalar arguments and passes owned references to the
dispatcher. The dispatcher lends them to `env.vir_js_call_objects` and releases
them when the call returns. Ordinary host imports can use immediate Lean
`Bool` and `Float` in addition to `Js` values such as `Js.String`. JavaScript
uses the existing object codecs for those scalars and returns an owned Lean
object. The float codec preserves signed zero, infinities and NaN. Invalid
results trap for pure calls and propagate an IO error for effectful calls.

The native `vir_resource_is_null` checks a live JS resource root with
`table.get` and `ref.is_null`. It returns true for JS `null` and false for JS
`undefined` or any other live value, without entering JavaScript.
Its boxed native entry has exactly one argument. The binding layer gives the
registered extern a monomorphic borrowed `JsHandle` parameter in
`Vir.Js.Types`. The catalog uses Lean's generated boxed adapter. Put the
phantom type parameter on a Lean wrapper:

```lean
namespace Lean.Vir.Js.Nullable
@[inline] def isNullHandle {α : Type} (value : @& Js.Nullable α) : Bool :=
  isNullNative value.handle
end Lean.Vir.Js.Nullable
```

Inlining leaves a unary call to the extern. An erased binder on the extern
itself would still occupy a boxed argument slot.
Native Lake linking uses a host stub that reports the Wasm requirement if the
primitive is called. The Wasm link supplies the resource-table implementation.

Package generation and preparation reject nullary pure host declarations: upstream native lookup treats
zero-arity declarations as addresses of constant storage, not callable function
pointers. Use an explicit `Unit` argument for a callable pure import. This is distinct
from an effectful import with no JavaScript arguments, whose IR
arity includes its world argument.

Converted Lean functions use the same retained-object cells, weak finalizer and
terminal tracking set as JSL values. Their JavaScript wrappers keep the declared
argument/result types and effect for automatic conversion. Package-state admission
already excludes installing a new generation while callbacks from one are live.
`vir_closure_apply_objects` borrows the function from its live cell, receives
effect and argument count by value, and takes an invocation-owned reference
before applying it.
Reentry can release the wrapper without invalidating that active invocation.
The native closure-root vector/free list and its root/release exports are retired;
this requires matching JavaScript and Wasm assets from the same build.

For a runtime import the fourth argument of `env.vir_js_call_objects` points
to an initially empty exception slot on the current stack frame. Plain IO
and pure imports receive a null pointer. An eligible provider that throws
synchronously can transfer one owned resource into the slot after successful
rollback and return zero. The trampoline wraps the handle in
`RuntimeFailure.js`. An uncaught JS exception reaches `env.vir_js_uncaught`
as a borrowed handle while the enclosing result is live. An explicit
`RuntimeM.run` uses the native extern `vir_runtime_rethrow` to call the
same hook while its borrowed handle is live. It returns an ordinary IO
failure and requires no host binding lookup.

Other host exceptions use an out-of-band error slot, preserving the
original JavaScript Error at the owning named/closure/initializer boundary.
Effectful imports return `IO.Result.error`, but the retained JavaScript error
quarantines the owning invocation even if Lean catches that IO error. Further
effectful host imports return an error without executing bindings; a subsequent
pure import traps because it has no error carrier. Ordinary Lean IO call errors
and host exceptions without an exceptional Wasm unwind leave an installed
instance reusable for a later JavaScript call. Expected host-domain failures
should use explicit result values. Pure import failures never fabricate values.
Named calls, callbacks and initializers include Lean's formatted IO error text in their diagnostics.

The SDK transfers consuming call arguments before Wasm entry. Any exception
escaping an exported Wasm function retires that instance: further calls,
callbacks, startup and package installation fail synchronously. A binding
cannot swallow a nested fatal call and resume its outer Lean frame; transactional
host resources roll back. The guarded export facade is runtime-owned and must
not be replaced or bypassed with raw exports. Constructor failure before the
facade exists is an instantiation failure; the factory never returns that
instance. Failure is latched before inspecting an arbitrary thrown value;
non-stringifiable objects and proxies are retained as raw error causes. The
private latch publishes its first transition through `runtime.onFailure`, with
asynchronous, isolated listener delivery even when the exception was caught.

Disposal after a fatal failure runs JavaScript cleanup and invokes the narrow
Wasm resource-table clear operation. Clearing uses table operations and fixed
globals without entering the interpreter, touching Lean heap objects, allocating
or calling host functions. It does not call decrements, frees, closure releases
or package abort; the guard also permits the three resource-count diagnostics
and the two trap-message reads.
Those allocations remain with the abandoned instance until it is collectible.
This makes no claim that traps unwind C++ frames or release every Lean object.
Recovery creates a fresh factory runtime. Raw Wasm callers must likewise discard
an instance after a trap; the raw ABI does not implement stack recovery.
Callbacks and Lean-backed JS handles retain ordinary reachability semantics
until disposal; they cannot invoke the failed instance.

## Explicit limitations

| Boundary | Current behavior and limit |
| --- | --- |
| Tasks and blocking IO | `Task.pure`, `Task.get` and `Task.map` support only the exercised synchronous, already-resolved mode. There is no task scheduler or general blocking-IO implementation. |
| Native thunk forcing | `Thunk.mk`/`Thunk.get` wrappers can link, but the native forcing path cannot apply an interpreter closure as a compiled function pointer. Supporting this requires a closure-aware design. |
| Proof-bearing native calls | `Int.divExact`, `Nat.divExact`, `String.Internal.ugetUTF8Byte`, `String.get'`, `String.getUtf8Byte`, `String.next'`, `UInt16.ofNatLT` and `USize.ofNat32` remain unsupported pending independent calling-convention checks. |
| Parser environment policy | `evalConstCore` delegates to upstream `lean_eval_const`; `isReservedName` delegates to packaged IR; the raw `evalCheckMeta` provider accepts the check. This is not full Lean environment-policy fidelity. |
| Budget, tracing and options | `check_system` enforces only the linear-memory stack limit; heartbeat, stack-info, timing and trace hooks are inert. Boolean option lookup returns its default; option registration exposes no discovery. Do not infer cancellation, budget enforcement or trace-sensitive behavior. |
| Environment queries | Sorry-dependency and export-name lookup return `none`. Initializer-name queries are package-backed and aligned with the table run through `interpreter::run_init` in the persistent package session. |
| Lazy constant providers | Pinned generated constants use eight local single-threaded `*_once_cold` providers implementing the [pinned `lean_once_cell_t` ABI](https://github.com/leanprover/lean4/blob/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b/src/include/lean/lean.h#L3374). The upstream [`lean_obj_once_cold` implementation](https://github.com/leanprover/lean4/blob/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b/src/runtime/object.cpp#L2896) waits on its atomic lock and marks object results persistent. VIR's replacement in [`runtime/once.cpp`](../../wasm/upstream_shim/runtime/once.cpp#L17) preserves exactly-once initialization and persistent object roots without atomic waits or WASI clocks. Nested initialization of a different cell remains valid; recursive initialization of the same cell traps by VIR policy, and the host must retire that instance. The build renames only the upstream definitions; pinned sources remain unchanged. |
| Local IO providers | `IO.initializing` is scoped true during package initializer execution and restored afterward. `lean_io_eprintln` consumes and discards its string; no stderr sink is installed. Call/initializer IO errors have separate detailed diagnostics. |
| `ST.Ref` primitives | The single-threaded shim provides `mkRef`, `get`, `swap`, `put`, and `take`. Lean implements `set` by discarding the result of `swap`. `take` leaves the slot empty until `put` restores it. `get`, `take`, and `swap` on an empty slot panic with `null reference read`. |
| Native exceptions | C++ exception throwing and assertion-violation paths trap; the SDK retires the instance. A thrown Lean exception's `what()` text (or another type's mangled name) is recorded first and becomes the failure message. They do not provide ordinary native exception recovery. |
| Expression pretty printing | The fixture supports `Std.Format.pretty`. `Lean.PrettyPrinter.ppExpr` additionally needs Meta/Environment tasks/promises and parenthesizer/formatter support; see [the existing boundary analysis](../development/EXAMPLES_AND_FIXTURES.md#known-pretty-printer-boundary). |

Use the resolved native catalog and [fixture coverage](../development/EXAMPLES_AND_FIXTURES.md) for
the supported surface, not an inferred promise of full Lean runtime support.

### Provider capability boundaries

These providers serve the packaged interpreter, whose environment and options
are fixed. They do not emulate a compiler session.

| Provider | Live role | Supported limit |
| --- | --- | --- |
| `check_system`, `reset_heartbeat`, `save_stack_info` | Interpreter/kernel budget checkpoints | `check_system` raises a Lean exception ("deep recursion was detected …") when less than 64 KiB of the shadow stack remains (a quarter of a smaller stack), so deep recursion reports a message instead of an out-of-bounds trap. No cancellation, timeout or heartbeat enforcement. Clients needing interruption must own a worker/process boundary. |
| `time_task`, `scope_trace_env` | Interpreter entry instrumentation | No timing/trace capture from these hooks; SDK call timing measures its own boundaries. |
| `options::get_bool`, `register_option` | Interpreter's default policy and option setup | Returns the supplied Boolean default; no general option store or declaration discovery. |
| `elab_environment::to_kernel_env` | Fixed environment reference plumbing | Retains the existing object; does not construct missing compiler metadata. |
| `lean_decl_get_sorry_dep`, `lean_get_export_name_for` / `lean_ir_get_export_name_at` | Upstream interpreter declaration admission/native-name fallback | Return `none`; neither sorry checking nor compiler `@[export]` metadata is supplied. Native lookup remains allowlisted. |
| `lean_eval_check_meta` | Packaged parser/evaluation policy | Accepts the meta check. Packages requiring full compiler phase enforcement are outside this environment. |
| `lean_is_reserved_name` | Parser reserved-name query | Delegates to packaged Lean IR; its declaration closure must be included. |
| Initializer-name lookup, `IO.initializing`, ST refs | Package initialization and runtime state | Real package-backed lookup and single-threaded reference ownership; no general concurrent runtime. |
| `lean_io_eprintln` | Lean IO diagnostic side effect | Intentionally silent. Existing explicit console host bindings are available to client-authored code; no additional diagnostic sink was found necessary. |

These limits remain unchanged because live callers depend on the narrow
package environment. The parser/Expr and upstream fixture checks cover exercised
behavior, not general elaborator, kernel-environment or scheduler support.


## Validation

[Native tooling](../../scripts/native/README.md) owns registry and wrapper checks;
[HARNESS.md](../HARNESS.md) selects checks and prerequisites. `npm run probe:upstream`
produces the strict-link boundary report at `build/upstream-probe/boundary.md`.
Use `npm run inspect:native-wrappers` for the generated/handwritten classification
and `npm run check:native-externs` for compiler-metadata resolution. Generated
registries, wrappers and cached objects stay under ignored `build/`.
