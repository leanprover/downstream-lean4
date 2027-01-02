# Upstream Interpreter Boundary

VIR executes Lean 4's unmodified `third_party/lean4-src/src/library/ir_interpreter.cpp`
in `wasm32-wasip1` over package-owned `Lean.IR.Decl` objects. See
[HOST_BINDINGS.md](HOST_BINDINGS.md) for JS identity/lifetime and
[OBJECT_ABI.md](OBJECT_ABI.md) for object-helper exports.

## Boundary and provenance

[`scripts/build-upstream-probe.sh`](../../scripts/build-upstream-probe.sh)
compiles upstream runtime/kernel sources, pinned stage0 modules from
[`native-support-sources.txt`](../../wasm/upstream_shim/native-support-sources.txt),
and the [local WASI shim](../../wasm/upstream_shim/README.md) (`LEAN_MIMALLOC`
disabled; ordinary allocator used; `githash.h` records the pinned commit).

- **Constructors & lookup:** Stage0 `Init/Prelude.c` supplies `Name`
  constructors; the active compiler generates `Level`/`Expr` providers (tested
  against native Lean by `npm run test:constructor-providers`); `Init.Data.Nat.BigRuntime`
  is compiled from source when present. Stage0 `ConstMap.c`/`ConstTrie.c` +
  `const_cache.cpp` back imported constant lookup (1 MiB in the default 4 MiB
  initial Wasm memory).
- **Interpreter ABI guard:** [`scripts/native/interpreter-abi.mjs`](../../scripts/native/interpreter-abi.mjs)
  inspects the selected Lean tree's lookup hooks (`lean_get_imported_decl_module`
  on 4.37; `lean_ir_get_module_name_at` / module-index hooks on 4.38+), Float
  conversion ownership flags, module-scoped `run_init` / `lean_ir_get_sorry_dep_at`
  (`VIR_IR_INIT_MOD_ARG`, `lean4#17181`), and reusable cache hooks
  (`VIR_IR_REUSABLE_CACHES`, `lean4#17253`), stopping the build on mismatches.
  On 4.38+ (`lean4#16701`), a declaration-only `event_loop.h` overlay lets
  unreferenced libuv hooks dead-strip while `io_stubs.cpp` provides
  `exit_without_finalization` / `lean_io_exit`. When `VIR_IR_INIT_MOD_ARG` is
  active, `persistent_ir_interpreter.cpp` passes borrowed `lean_box(0)`
  (`Name.anonymous`) to `run_init` and `runtime_environment_stubs.cpp` stubs
  `lean_ir_get_sorry_dep_at`. When `VIR_IR_REUSABLE_CACHES` is active,
  `lean_environment_imports_permanent` returns `0` so
  `reset_package_interpreter()` destroys session caches instead of carrying
  stale `m_env = lean_box(0)` entries across package reloads,
  `scope_restore_num_heartbeats` delegates to `alloc.cpp`, and single-threaded
  thread-finalizer hooks stay inert.
- **Reference operations:** The ABI guard checks the argument types and
  ownership in `lean.h`. On compilers that inline `ST.Ref`, release builds
  omit the inline assertions. For generated VIR wrappers,
  [checked_st_ref.h](../../wasm/upstream_shim/runtime/checked_st_ref.h)
  routes even ordinary references through the checked `*_mt` hooks in
  [io_stubs.cpp](../../wasm/upstream_shim/runtime/io_stubs.cpp). These hooks
  use direct slot access because the Wasm runtime is single-threaded.
  The pinned compiler calls the same implementation under its original
  symbol names. Both paths retain the result of a read and transfer the
  previous value on `swap` or `take`.
- **Closed native lookup:** `dlsym` admits only the generated native registry
  and fixed host dispatchers; project C/C++ extensions use
  [CLIENT_NATIVE_EXTERNS.md](CLIENT_NATIVE_EXTERNS.md). `Expr.bvar` rejects
  indices above `1048574` before kernel traps.

## Monotonic time & native floating-point math

- **Time:** In module initializers (exports cannot use `IO`),
  `IO.monoNanosNow` / `IO.monoMsNow` read WASI `CLOCK_MONOTONIC`
  (backed by `performance.now()`, clamped non-decreasing per instance; other
  clocks return `ENOSYS`).
- **Float / Float32 math:** Ordinary Lean operations (e.g. `Float.exp`, `fma`,
  `Float.round`/`Float32.round` [halfway away from zero, unlike `Math.round`],
  `Float.minimum`/`maximum` [IEEE-754 NaN and signed-zero semantics]) are
  selected by [`Vir/Compiler/NativeExterns.lean`](../../Vir/Compiler/NativeExterns.lean)
  and linked libm (transcendentals are not promised bit-identical across libm
  implementations; see [JS_VALUES.md](JS_VALUES.md)).

## Native boxed wrappers

[`NativeExternSpec`](../../Vir/Compiler/NativeExterns.lean) holds VIR policy
(Lean IR metadata supplies parameter borrow bits, types, and C symbols unless
overridden via `symbolOverride?`). The Lean wrapper generator emits a single
registry for handwritten adapters, constants and compiler-generated adapters.
`npm run check:native-wrappers` checks the built-in registry against the catalog
and the handwritten implementations. The catalog records each target exactly
as Lean names it. A trailing underscore in the declaration, for instance,
changes how Lean escapes the separator before the boxed suffix.

- Set `generateBoxedWrapper := true` whenever Lean's normal `_boxed` adapter
  suffices (e.g. `ByteArray.usize`/`uset`/`beq`, `Float.toUInt8`/`toInt64`,
  `Char.ofNatAux`). The interpreter looks up each adapter by Lean's
  `getSymbolStem` for the declaration. For example, `USize.ofNat32` takes
  an erased proof and `USize.ofNat` takes just a Nat. Their distinct adapters
  both call the unary C provider `lean_usize_of_nat`. The package report names
  the provider. The only supported native constant is
  `ByteArray.empty`. Its registry entry points to the initialized object slot
  `l_ByteArray_empty`. The interpreter dereferences that slot directly.
- The [generator](../../tools/GenerateNativeWrappers.lean) rejects duplicate
  lookup stems, including those of handwritten adapters. When comparing
  declarations that call the same C provider, it omits void and erased
  parameters as Lean's C emitter does.
  Built-in adapters can pass through the same `lean_object*` result with
  `tagged` and `tobject` annotations. The proof-bearing `String.Pos.set`
  takes an owned, in-bounds position. `String.Pos.Raw.set` and `String.set`
  borrow a potentially out-of-bounds offset. The C provider
  `lean_string_utf8_set` borrows the index. Only this parameter may differ
  in ownership, and each adapter retains Lean's own reference handling.
  Neither exception applies to [client declarations](CLIENT_NATIVE_EXTERNS.md#validation).
  Agreement between declarations alone cannot verify the C implementation's
  reference counting.
- **Handwritten boxed allowlist (5 entries):** Only five handwritten `___boxed`
  adapters remain in [`native_symbols.cpp`](../../wasm/upstream_shim/runtime/native_symbols.cpp)
  (enforced by `scripts/native/inventory-native-wrappers.mjs`): the three
  borrowed-result ownership adapters (`Array.ugetBorrowed`,
  `Array.getInternalBorrowed`, `Array.get!InternalBorrowed`) plus two WASI
  float conversion adapters (`lean_float_of_nat___boxed`,
  `vir_float_of_scientific___boxed`).
- **Strict linking:** Local exceptions, generated adapters, and stage0 support
  prelink in that precedence order (duplicate tolerance audited by `llvm-nm`),
  and both final Wasm outputs treat linker warnings as errors (`--fatal-warnings`)
  so Wasm signature mismatches fail at link time rather than silently trapping.

## Real IR and declaration lookup

`lean_ir_find_env_decl` (`_in` on 4.38+) and `lean_ir_find_env_decl_boxed`
(`_at` on 4.38+) delegate behind
[`wasm/upstream_shim/package/decl_provider.h`](../../wasm/upstream_shim/package/decl_provider.h)
(returning `Option Decl` on 4.37, `Option (Decl × Nat)` with module `0` on
4.38+ for unboxed lookup). Decoded `Fun`/`Extern` declarations are owned by the
package provider and indexed via `lean::name_hash_map` (never instantiating
compiler `Lean.IR.declMapExt`); `IRType.struct`/`union` fail at package
generation.

## Package instance lifecycle

Each `WebAssembly.Instance` hosts one persistent interpreter session (sharing
declaration and lazy nullary caches across initializers, named calls, and
callbacks) over a fixed environment/options pair.

1. `vir_begin_ir_package_set` clears candidate state.
2. `vir_append_ir_package` validates format-14 members, decodes tables/metadata
   eagerly, and rejects duplicate declarations/globals/imports/exports.
3. `vir_prepare_ir_package_set` builds indices, checks native/host extern
   availability and required `_boxed` companions, and allocates 1-based export
   slots.
4. JS validates the manifest and calls `vir_validate_package_contract`
   (required under ABI 5; compares structural `nameKey` and call metadata).
5. `vir_finish_ir_package_set` runs dependency-first initializers via
   `interpreter::run_init` (functions decode lazily on first lookup).

**State & failure rules:** Begin/append/prepare/finish return `1` on success,
`0` on failure (`vir_package_decl_count` reports counts separately; empty
0-declaration packages are valid). Pre-init failures allow retry on an empty
runtime (a failed `append` leaves previously staged members intact; a failed
`prepare` requires `vir_abort_ir_package_set` or `vir_begin_ir_package_set`
before retrying; `abort` before init is idempotent and preserves
`vir_last_package_error`; repeated `finish` fails without rerunning
initializers or unloading a ready package). **Any initializer failure
permanently retires the instance** (no rollback of external effects; recover
with a fresh factory instance; see
[JS_RUNTIME_API.md](JS_RUNTIME_API.md#runtime-generations) and
[matching runtime assets](JS_RUNTIME_API.md#matching-runtime-assets)).

## Package call ABI, host imports, and callbacks

- **Named calls:** JS maps full `entry` → export index → `vir_resolve_call_export`
  → 1-based slot → `vir_call_resolved_objects(slot, argv, argc)`. Structural
  `nameKey` (manifest **17**) governs binary/registry agreement (no display-name
  fallback). Calls consume `argv`, return owned result or `0` (read
  `vir_call_error` only on `0`). Does not use `interpreter::run_main`.
- **Host imports (`@[vir_js]`):** Preparation replaces each host extern with an
  IR wrapper invoking `vir_js_dispatch_0`..`15` (max 15 JS value args outside
  erased prefix and world token; nullary pure host externs are rejected—use `Unit`
  or an effect). `vir_resource_is_null` tests `null` directly in Wasm via
  `table.get` + `ref.is_null` (monomorphic `JsHandle` parameter).
- **Callbacks:** `vir_closure_apply_objects` borrows the function from its
  retained cell, takes an invocation-owned ref (safe across reentrant release),
  and consumes `argv`.
- **Exceptions & traps:** Runtime imports pass a stack-frame exception slot as
  the 4th argument of `env.vir_js_call_objects` (`Lean.Vir.Error.js`; uncaught
  values cross `env.vir_js_uncaught` / `vir_runtime_rethrow` and leave exports
  unchanged). Failed rollback, resource-root exhaustion, pure throws, or C++
  traps record text in `runtime/trap_diagnostics.cpp` and permanently retire the
  instance (post-trap `dispose()` runs only the six permitted post-trap exports;
  see [OBJECT_ABI.md](OBJECT_ABI.md#post-trap-resource-root-invariants)).

## Explicit limitations

| Area | Current behavior and limit |
| --- | --- |
| Tasks & blocking IO | `Task.pure`/`get`/`map` only (synchronous already-resolved); no scheduler or blocking IO. |
| Native thunks | `Thunk.pure` allocates an already-evaluated thunk (`m_closure = null`); `Thunk.mk`/`get` cannot force an interpreter closure as a compiled function pointer. |
| Proof-bearing natives | `Int.divExact`, `Nat.divExact`, `String.Internal.ugetUTF8Byte`, `String.get'`, `String.getUtf8Byte`, `String.next'` remain unsupported pending calling-convention verification. |
| Stack, budget & tracing | `check_system` throws C++ `lean::throwable` (`"deep recursion was detected ..."`) when < 64 KiB (or ¼ of a smaller stack) remains on the shadow stack, recording the diagnostic and **trapping/retiring** the Wasm instance rather than producing an anonymous out-of-bounds trap; `scope_restore_num_heartbeats` restores `alloc.cpp`'s counter; heartbeat enforcement, stack-info, thread finalizers, `time_task`, and `scope_trace_env` are inert (use a worker/process for interruption). |
| Options & environment metadata | `options::get_bool` returns its default (no option store); `lean_decl_get_sorry_dep` / `lean_ir_get_sorry_dep_at` and `lean_get_export_name_for` / `_at` return `none`; `lean_environment_imports_permanent` returns `0`; `lean_eval_check_meta` always accepts; `lean_is_reserved_name` delegates to packaged IR; `elab_environment::to_kernel_env` retains the fixed env. |
| Lazy constants (`once.cpp`) | Eight single-threaded `*_once_cold` providers implement Lean's [`lean_once_cell_t` ABI](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/include/lean/lean.h#L4005) ([upstream `lean_obj_once_cold`](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/runtime/object.cpp#L2597)) without atomic waits or WASI clocks; same-cell recursion traps and retires the instance. |
| `ST.Ref` & local IO | Single-threaded `mkRef`/`get`/`swap`/`put`/`take`, plus `getField` when the compiler supplies it. Reading an empty slot through a VIR wrapper panics. `IO.initializing` is `true` only during `run_init`. `lean_io_eprintln` reports Lean panics to WASI stderr (`console.error` with the default JS imports). |
| C++ exceptions & `ppExpr` | C++ exceptions/assertions trap and retire the instance (capturing `what()` text); `Std.Format.pretty` is supported, not `Lean.PrettyPrinter.ppExpr` ([EXAMPLES_AND_FIXTURES.md](../development/EXAMPLES_AND_FIXTURES.md#known-pretty-printer-boundary)). |

## Validation

See [scripts/native/README.md](../../scripts/native/README.md) and
[HARNESS.md](../HARNESS.md#native-and-host-boundaries) (`npm run probe:upstream`
writes `build/upstream-probe/boundary.md`; `npm run check:native-externs`,
`npm run check:native-wrappers`, `npm run inspect:native-wrappers`).
