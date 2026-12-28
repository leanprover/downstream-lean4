/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

#include "io_error.h"

#include "runtime/io.h"
#include "util/io.h"

extern "C" void vir_js_uncaught(b_lean_obj_arg handle);

// RuntimeM.run crosses into ordinary IO. Record the value before the
// generated boxed wrapper releases the borrowed handle.
extern "C" lean_obj_res vir_runtime_rethrow(b_lean_obj_arg handle) {
    vir_js_uncaught(handle);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("uncaught JavaScript exception")));
}

namespace lean::vir {

std::string io_result_error_message(object * result, call_effect effect) {
    if (result == nullptr || lean_io_result_is_ok(result)) {
        return {};
    }
    object * error = lean_io_result_get_error(result);
    if (effect == call_effect::runtime) {
        if (lean_is_scalar(error) || !lean_is_ctor(error) || lean_ctor_num_objs(error) != 1) {
            return "invalid runtime failure representation";
        }
        unsigned const tag = lean_obj_tag(error);
        if (tag == static_cast<unsigned>(runtime_failure::js)) {
            vir_js_uncaught(lean_ctor_get(error, 0));
            return "uncaught JavaScript exception";
        }
        object * message = lean_ctor_get(error, 0);
        if (tag != static_cast<unsigned>(runtime_failure::lean) || lean_is_scalar(message) ||
            !lean_is_string(message)) {
            return "invalid runtime failure representation";
        }
        size_t const size = lean_string_size(message);
        return std::string(lean_string_cstr(message), size == 0 ? 0 : size - 1);
    }
    // lean_io_error_to_string consumes an owned error argument.  Keep the
    // result's borrowed child alive for the caller's eventual lean_dec.
    lean_inc(error);
    object * text = lean_io_error_to_string(error);
    size_t const size = lean_string_size(text);
    std::string message(lean_string_cstr(text), size == 0 ? 0 : size - 1);
    lean_dec(text);
    return message;
}

}
