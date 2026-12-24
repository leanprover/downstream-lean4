/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include "interpreter_bridge.h"
#include "lookup_args.h"

#include "package/decl_provider.h"

#include <stddef.h>
#include <stdint.h>

#include "library/ir_interpreter.h"
#include "runtime/object.h"

extern "C" {
extern lean_object * l_ByteArray_empty;
extern lean_object * l_System_Platform_numBits;
extern lean_object * l___private_Init_Data_Repr_0__Nat_reprArray;
lean_obj_res lean_system_platform_nbits(lean_obj_arg);
}

namespace lean {
namespace {

lean_obj_res mk_some_borrowed(b_lean_obj_arg value) {
    object * obj = lean_alloc_ctor(1, 1, 0);
    lean_inc(value);
    lean_ctor_set(obj, 0, value);
    return obj;
}

#if VIR_IR_APP_MOD_LOOKUPS
lean_obj_res mk_some_decl_with_mod(b_lean_obj_arg decl) {
    object * pair = lean_alloc_ctor(0, 2, 0);
    lean_inc(decl);
    lean_ctor_set(pair, 0, decl);
    lean_ctor_set(pair, 1, lean_box(0));
    object * opt = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(opt, 0, pair);
    return opt;
}
#endif

} // namespace

namespace vir {

void ensure_runtime_initialized() {
    static bool initialized = false;
    if (!initialized) {
        initialize_object();
        // Linked stage0 code reads these module constants, but no full module
        // initializer runs here. Compiled Nat.reprFast needs both, for example
        // to print an IO.Error's OS code. Use Lean's own platform width, and an
        // empty table of cached small numerals so every value is formatted.
        l_System_Platform_numBits = lean_system_platform_nbits(lean_box(0));
        l___private_Init_Data_Repr_0__Nat_reprArray = lean_mk_empty_array();
        lean_mark_persistent(l___private_Init_Data_Repr_0__Nat_reprArray);
        l_ByteArray_empty = lean_mk_empty_byte_array(lean_box(0));
        lean_mark_persistent(l_ByteArray_empty);
        initialized = true;
    }
}

void ensure_ir_interpreter_initialized() {
    static bool initialized = false;
    if (!initialized) {
        ensure_runtime_initialized();
        initialize_ir_interpreter();
        initialized = true;
    }
}

object * run_interpreter_function(object * fn_obj, size_t argc, object ** args) {
    ensure_ir_interpreter_initialized();
    return run_package_interpreter_function(fn_obj, argc, args);
}

} // namespace vir

namespace {

// Run Lean's object runtime initialization from the reactor's `_initialize`
// (and WASI command `_start`) so external classes, `g_array_empty`, and
// `g_saved_stderr` are initialized before any export executes.
struct runtime_initializer {
    runtime_initializer() {
        vir::ensure_runtime_initialized();
    }
};

static runtime_initializer g_runtime_initializer;

} // namespace
} // namespace lean

extern "C" lean_obj_res lean_ir_find_env_decl(lean_obj_arg env, lean_obj_arg n) {
    lean_obj_res result = lean_box(0);
    if (b_lean_obj_res decl = lean::vir::find_package_decl(n)) {
#if VIR_IR_APP_MOD_LOOKUPS
        result = lean::mk_some_decl_with_mod(decl);
#else
        result = lean::mk_some_borrowed(decl);
#endif
    }
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(n);
    return result;
}

#if VIR_IR_APP_MOD_LOOKUPS
extern "C" lean_obj_res lean_ir_find_env_decl_in(lean_obj_arg env, lean_obj_arg mod, lean_obj_arg n) {
    lean_obj_res result = lean_box(0);
    if (b_lean_obj_res decl = lean::vir::find_package_decl(n)) {
        result = lean::mk_some_decl_with_mod(decl);
    }
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(mod);
    lean::vir::release_lookup_arg(n);
    return result;
}

extern "C" lean_obj_res lean_ir_find_env_decl_boxed_at(lean_obj_arg env, lean_obj_arg mod, lean_obj_arg n) {
    lean_obj_res result = lean_box(0);
    if (b_lean_obj_res decl = lean::vir::find_package_boxed_decl(n)) {
        result = lean::mk_some_borrowed(decl);
    }
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(mod);
    lean::vir::release_lookup_arg(n);
    return result;
}
#else
extern "C" lean_obj_res lean_ir_find_env_decl_boxed(lean_obj_arg env, lean_obj_arg n) {
    lean_obj_res result = lean_box(0);
    if (b_lean_obj_res decl = lean::vir::find_package_boxed_decl(n)) {
        result = lean::mk_some_borrowed(decl);
    }
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(n);
    return result;
}
#endif

extern "C" uint32_t vir_upstream_target_pointer_bytes(void) {
    return sizeof(void *);
}
