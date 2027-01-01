/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include <cstdlib>
#include <stdio.h>
#include <wasi/api.h>

#include "runtime/io.h"
#include "runtime/object.h"
#include "checked_st_ref.h"

static uint8_t g_vir_io_initializing = 0;

extern "C" void vir_set_io_initializing(uint8_t value) {
    g_vir_io_initializing = value ? 1 : 0;
}

extern "C" uint8_t vir_get_io_initializing(void) {
    return g_vir_io_initializing;
}

extern "C" uint8_t lean_io_initializing(void) {
    return g_vir_io_initializing;
}

static uint64_t mono_nanos_now() {
    // Preview 1 returns uint64 nanoseconds directly.
    __wasi_timestamp_t nanos;
    if (__wasi_clock_time_get(__WASI_CLOCKID_MONOTONIC, 1, &nanos) != 0)
        lean_internal_panic("WASI monotonic clock unavailable");
    return nanos;
}

extern "C" lean_obj_res lean_io_mono_nanos_now() {
    return lean_uint64_to_nat(mono_nanos_now());
}

extern "C" lean_obj_res lean_io_mono_ms_now() {
    return lean_uint64_to_nat(mono_nanos_now() / 1000000);
}

extern "C" lean_obj_res lean_st_mk_ref(lean_obj_arg value) {
    lean_ref_object * ref = reinterpret_cast<lean_ref_object *>(lean_alloc_small_object(sizeof(lean_ref_object)));
    lean_set_st_header(reinterpret_cast<lean_object *>(ref), LeanRef, 0);
    ref->m_value = value;
    return reinterpret_cast<lean_object *>(ref);
}

// A read borrows the slot. get and getField retain their result, whereas
// swap and take transfer the slot's ownership to the caller.
static lean_object * checked_ref_value(b_lean_obj_arg ref) {
    lean_object * value = lean_to_ref(ref)->m_value;
    if (value == nullptr) lean_internal_panic("null reference read");
    return value;
}

extern "C" lean_obj_res lean_st_ref_get(b_lean_obj_arg ref) {
    lean_object * value = checked_ref_value(ref);
    lean_inc(value);
    return value;
}

#if VIR_RUNTIME_INLINE_ST_REF
extern "C" lean_obj_res lean_st_ref_get_field(b_lean_obj_arg ref, uint32_t idx) {
    lean_object * result = lean_ctor_get(checked_ref_value(ref), idx);
    lean_inc(result);
    return result;
}
#endif

extern "C" lean_obj_res lean_st_ref_swap(b_lean_obj_arg ref, lean_obj_arg value) {
    lean_object * old_value = checked_ref_value(ref);
    if (!lean_is_st(ref)) lean_mark_mt(value);
    lean_to_ref(ref)->m_value = value;
    return old_value;
}

// put also accepts the empty slot left by take.
extern "C" lean_obj_res lean_st_ref_put(b_lean_obj_arg ref, lean_obj_arg value) {
    if (!lean_is_st(ref)) lean_mark_mt(value);
    lean_ref_object * ref_obj = lean_to_ref(ref);
    lean_object * old_value = ref_obj->m_value;
    ref_obj->m_value = value;
    if (old_value != nullptr) lean_dec(old_value);
    return lean_box(0);
}

extern "C" lean_obj_res lean_st_ref_take(b_lean_obj_arg ref) {
    lean_object * value = checked_ref_value(ref);
    lean_to_ref(ref)->m_value = nullptr;
    return value;
}

// Lean reports recoverable panics here. The default JS imports forward stderr
// to console.error.
extern "C" lean::obj_res lean_io_eprintln(lean::obj_arg s) {
    fwrite(lean_string_cstr(s), 1, lean_string_size(s) - 1, stderr);
    fputc('\n', stderr);
    lean_dec(s);
    return lean_io_result_mk_ok(lean_box(0));
}

#if VIR_RUNTIME_EXIT_HOOKS
namespace lean {

// Upstream Lean 4.38 (lean4#16701) routes runtime panics through these io.cpp
// exit hooks. WASI has no libuv loop to stop; preserve stream flushing and
// delegate termination to WASI proc_exit via _Exit / exit.
[[noreturn]] void exit_without_finalization(int code) {
    fflush(stdout);
    fflush(stderr);
    std::_Exit(code);
}

extern "C" [[noreturn]] lean_obj_res lean_io_exit(uint8_t code, uint32_t) {
    std::exit(code);
}

} // namespace lean
#endif
