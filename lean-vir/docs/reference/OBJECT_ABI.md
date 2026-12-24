# Lean Object ABI

This reference describes the JavaScript-driven construction, inspection, and
ownership path for Lean runtime objects. Object construction and ownership are
within VIR's official [support scope](../SUPPORT.md); automatic conversion of
records and custom inductives remains experimental.

Interface descriptors stay in the embedded JSON manifest and JS runtime helpers;
the C++ call path consumes only direct summary metadata.

## Boundary policy

- **Host-owned JS values (resource lane):** Registered `@[vir_js_interface]`
  views (such as `Lean.Vir.Browser.Element`, `Lean.Vir.Browser.Event`,
  `Lean.Vir.React.Root`, `Js.String`, `Js.Any`) appear **directly** at the
  boundary; package classification rejects wrapping a registered view in an
  extra `Lean.Vir.Js`. Parameterized JS handles and typed prop schemas use
  `Lean.Vir.Js α` (with phantom marker `α`).
- **Plain Lean values (object ABI lane):** Scalars, strings, byte/float arrays,
  arrays, options, structures, and custom inductives cross by lowering/lifting
  real Lean objects via the exports below (not JS identity handles).

### Externref and foreign values

An unexported Wasm `externref` table roots exact JS values; each Lean external
object stores only its unsigned 32-bit root ID directly in its opaque `void *`
payload via `uintptr_t` (no separate ID allocation; `0` is reserved for
failure). Its finalizer releases the slot when the last Lean reference drops.
The current build is guarded to wasm32 (`uintptr_t` must hold 32-bit root IDs;
enabling wasm64 requires separately qualifying the Lean/JS pointer ABI).

Externref does not root Lean closures or heap values held by JS—converted
callbacks and `JSL` objects track that obligation in
[private lifetime state](HOST_BINDINGS.md#lean-backed-javascript-values).

```mermaid
flowchart LR
  JSValue["JS value"] --> Lower["JS lowering helpers"]
  Lower --> LeanObj["owned Lean object"]
  LeanObj --> Call["resolved interpreter call"]
  Call --> ResultObj["owned Lean result"]
  ResultObj --> Lift["JS lifting helpers"]
  Lift --> JSResult["JS result"]
  ResultObj --> Release["vir_obj_dec"]
```

## Export surface

`web/src/runtime/object-abi-exports.js` is the shared export-name manifest
consumed by the linker script, JS runtime, and smoke tests. Package loading and
raw Wasm memory allocation live in [UPSTREAM_BOUNDARY.md](UPSTREAM_BOUNDARY.md).

| Export | Role | Ownership and lifetime |
| --- | --- | --- |
| `vir_resolve_call_export` | Resolve zero-based manifest export index via export summary table. | Returns package-local slot; no ownership transfer. |
| `vir_call_resolved_objects` | Call resolved slot with lowered Lean object `argv`. | Consumes all `argv` objects once non-null `argv` is accepted (including on early failure/trap); returns owned result or `0`. |
| `vir_call_error` / `vir_call_error_size` | Borrowed pointer + byte length for last object-call diagnostic. | Borrowed until next object call or teardown. |
| `vir_obj_string` | Build Lean `String` from valid UTF-8 bytes (not checked). | Returns owned string object. |
| `vir_obj_string_data` / `vir_obj_string_size` | Inspect Lean `String` UTF-8 bytes + length. | Borrowed pointer into live string object. |
| `vir_obj_byte_array` | Build Lean `ByteArray` from bytes. | Returns owned byte-array object. |
| `vir_obj_byte_array_data` / `vir_obj_byte_array_size` | Inspect Lean `ByteArray` bytes + length. | Borrowed pointer into live byte-array object. |
| `vir_obj_array` | Build Lean `Array` from owned element objects. | Consumes elements on success; returns owned array. |
| `vir_obj_array_size` / `vir_obj_array_get` | Read `Array` length / element. | `get` returns a new owned element reference. |
| `vir_obj_ctor` | Allocate object-fields-only constructor. | Consumes field objects on success; returns owned ctor. |
| `vir_obj_ctor_layout` | Allocate constructor with object fields, `USize` slots, and packed scalar bytes. | Consumes object fields on success; returns owned ctor. |
| `vir_obj_ctor_scalar_data` | Inspect constructor scalar area after skipping `usize_field_count` slots. | Borrowed pointer into live ctor (`0` for immediate scalars; caller owns layout validity). |
| `vir_obj_scalar` / `vir_obj_is_scalar` / `vir_obj_scalar_value` | Build/test/read immediate scalar constructor values. | Non-null immediate value; `inc`/`dec` are no-ops. |
| `vir_obj_tag` / `vir_obj_field` | Read constructor tag / object field. | `field` returns a new owned reference. |
| `vir_obj_nat` / `vir_obj_nat_decimal` | Build Lean `Nat` / inspect as decimal text. | `nat` returns owned object; `decimal` borrows shim scratch buffer. |
| `vir_obj_int` / `vir_obj_int_decimal` | Build Lean `Int` / inspect as signed decimal text. | `int` returns owned object; `decimal` borrows shim scratch buffer. |
| `vir_obj_decimal_size` | Byte length of most recent decimal inspection result. | No ownership change. |
| `vir_obj_uint32` / `vir_obj_uint32_value` | Build / inspect boxed `UInt32`. | `uint32` returns owned object. |
| `vir_obj_uint64_scalar` / `vir_obj_uint64_value` | Build / inspect boxed `UInt64` as 64-bit Wasm scalar (JS `BigInt`). | `scalar` returns owned box (even for `0`); JS interprets signed `i64` as unsigned. |
| `vir_obj_usize_scalar` / `vir_obj_usize_value` | Build / inspect boxed `USize` as pointer-width scalar (`i32` on wasm32). | `scalar` returns owned box (even for `0`); JS interprets signed `i32` as unsigned. |
| `vir_obj_float` / `vir_obj_float_value` | Build / inspect boxed `Float`. | `float` returns owned object. |
| `vir_obj_float32` / `vir_obj_float32_value` | Build / inspect boxed `Float32`. | `float32` returns owned object. |
| `vir_obj_float_array` | Copy `len` contiguous little-endian f64 elements into Lean `FloatArray`. | Returns owned array (`0` on overflow or null source with `len > 0`). |
| `vir_obj_float_array_data` / `vir_obj_float_array_size` | Borrow f64 data pointer / element count of live `FloatArray`. | Caller keeps array live and unmodified while reading. |
| `vir_obj_level_zero` / `_succ` / `_max` / `_imax` | Build `Lean.Level` constructors. | Consumes child level(s) on success; returns owned level. |
| `vir_obj_level_param` / `_mvar` | Build `Lean.Level.param` / `.mvar` from dotted text or structural `Name` key (`s<hex>/`, `n<dec>/`). | Returns owned level object. |
| `vir_obj_literal_nat` / `_string` | Build `Lean.Literal.natVal` / `.strVal`. | Returns owned literal object. |
| `vir_obj_expr_bvar` | Build `Lean.Expr.bvar` (`0..1048574`). | Returns owned expr (`0` outside cached range). |
| `vir_obj_expr_fvar` / `_mvar` | Build `Lean.Expr.fvar` / `.mvar`. | Returns owned expr. |
| `vir_obj_expr_sort` / `_const` / `_app` / `_lambda` / `_forall` / `_let` / `_lit` / `_proj` | Build `Lean.Expr` constructors preserving cached metadata. | Consumes child object(s) on success; returns owned expr. |
| `vir_obj_expr_scalar_u8` | Inspect packed `Lean.Expr` scalar metadata (e.g. binder info). | No ownership change. |
| `vir_obj_name_string` / `vir_obj_name_string_size` / `vir_obj_name_key` | Inspect Lean `Name` as dotted text or canonical structural key (`s<hex>/`, `n<dec>/`). | Shares shim scratch buffer; `name_string` returns `0` for non-dotted names. |
| `vir_obj_resource` / `vir_obj_resource_externref` / `vir_obj_resource_is_valid` | Box/unbox `externref` resource and check external class + nonzero ID. | `resource` returns owned external object whose finalizer releases its root. |
| `vir_resource_is_null` | Test whether a live resource root holds JS `null`. | Borrows handle; `false` for `undefined` or unavailable roots. |
| `vir_resource_roots_clear` | Terminally drop all JS roots for this instance. | Idempotent; forbids future rooting; allowed after fatal trap. |
| `vir_resource_roots_active` / `_capacity` / `_reusable` | Diagnostic root-table counts (excluding reserved slot `0`). | Diagnostic only; allowed after fatal trap. |
| `vir_last_trap_message` / `vir_last_trap_message_size` | Borrowed pointer + byte length to C++ exception text that trapped this instance. | Fixed shim storage; no allocation; allowed after fatal trap. |
| `vir_closure_apply_objects` | Apply borrowed Lean function with effect tag and owned `argv` (does not type-check `argc`; caller supplies the trusted manifest signature). | Acquires invocation ref; consumes `argv` once accepted (even on invalid effect); returns owned result or `0`. |
| `vir_closure_call_error` / `vir_closure_call_error_size` | Borrowed pointer + byte length for last closure-call diagnostic. | Borrowed until next closure call or teardown. |
| `vir_obj_inc` / `vir_obj_dec` | Retain / release one Lean object reference. | Heap refcount update; immediate scalars are no-ops. |

Borrowed string, byte-array, float-array, and constructor scalar pointers become
invalid on `vir_obj_dec`, Wasm memory growth (always construct typed-array views
*after* the accessor returns), or runtime teardown. Decimal and `Name` scratch
pointers also invalidate on the next matching inspection call. Lists use generic
constructors (nil = scalar tag `0`, cons = tag `1` with head/tail); there are no
`vir_obj_list*` exports.

### Fixed-width integers

- Boxed `UInt64` crosses as signed `i64` (recovered via
  `BigInt.asUintN(64, result)`); wasm32 `USize` crosses as `i32` (`result >>> 0`,
  exact JS `Number`). Both codecs validate Number/BigInt/decimal-String inputs
  before calling Wasm; constructors allocate owned boxes even for `0`. Nested
  constructor `USize` fields read little-endian 32-bit slots directly via
  `vir_obj_ctor_scalar_data(object, 0)`. `Nat`/`Int` use decimal text transport.

### `FloatArray` data

- `vir_obj_float_array(values, len)` copies `len * 8` readable little-endian
  f64 bytes during the call (`len = 0` permits a null pointer).

## Ownership

- **Pointer lifetime:** Object pointers are scoped to one Wasm instance and
  never survive `VirRuntime.dispose()`, generation disposal, or teardown.
  `vir_obj_array`, `vir_obj_ctor`, and `vir_obj_ctor_layout` consume elements on
  success (on early failure before consumption, JS still owns them and must call
  `vir_obj_dec`). `vir_call_resolved_objects` dispatches to a generated `_boxed`
  declaration when present (falling back to the base declaration only when the
  summary does not require a boxed wasm32 boundary); both
  `vir_call_resolved_objects` and `vir_closure_apply_objects` consume all
  accepted `argv` objects even on failure or trap.
- **Resource roots:** Boxed JS `null` and non-resource objects both unbox to
  `null`; distinguish them with `vir_obj_resource_is_valid`. Metadata grows in
  64-slot chunks ahead of table growth (failed growth publishes no root; release
  needs no allocation).

### Post-trap resource root invariants
- **Fatal trap & post-trap safety:** If a pure host failure or C++ exception
  traps Wasm, the generation is permanently abandoned—JS cleanup must **not**
  re-enter Wasm to `vir_obj_dec` or inspect objects (create a fresh runtime
  instead). The **only** exports permitted after a trap are
  `vir_resource_roots_{clear,active,capacity,reusable}` and
  `vir_last_trap_message{_size}`.
- **Maintenance constraint (post-trap clear path):** Those permitted post-trap
  exports must remain strictly independent of the abandoned C stack, allocator,
  Lean heap, and host callbacks (a trap can bypass C-stack restoration).
  `vir_resource_roots_clear` intentionally fills the entire table capacity
  rather than walking allocator metadata—do **not** replace it with a metadata
  walk to optimize sparse teardown. Whenever those functions, their
  dependencies, the compiler, or build profile change, inspect their compiled
  Wasm bodies for calls, C-stack access, or heap/allocator dependencies and
  rerun `npm run test:resource-roots` and trap-retirement tests.

## Call path and limits

`VirRuntime.call` lowers and lifts all
[implemented manifest value types](JS_VALUES.md)
through owned Lean objects (caching validated constructor layout plans per
manifest owner). `Lean.Expr` uses real `vir_obj_expr_*` / `vir_obj_level_*`
constructors so cached expression metadata is preserved. String conversion
copies between JS UTF-16 and Lean UTF-8. Object calls trust generated summary
and layout metadata ([validation limits](IRPKG_FORMAT.md#validation-and-trust-limits));
always deploy [matching JS/Wasm assets](JS_RUNTIME_API.md#matching-runtime-assets).
