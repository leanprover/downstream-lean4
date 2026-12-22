/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

#include "runtime/io_error.h"

#include "runtime/io.h"
#include "runtime/object.h"

#include <stdio.h>
#include <string>

namespace {

unsigned g_uncaught_calls = 0;
lean_object * g_last_handle = nullptr;

bool check_runtime_error(
    char const * label,
    lean_object * failure,
    std::string const & expected_message,
    unsigned expected_calls,
    lean_object * expected_handle = nullptr) {
    lean_object * result = lean_io_result_mk_error(failure);
    g_uncaught_calls = 0;
    g_last_handle = nullptr;
    std::string const message =
        lean::vir::io_result_error_message(result, lean::vir::call_effect::runtime);
    bool const ok =
        message == expected_message &&
        g_uncaught_calls == expected_calls &&
        g_last_handle == expected_handle;
    if (!ok) {
        fprintf(
            stderr,
            "io_error_test failed (%s): message='%s' (expected '%s'), reports=%u (expected %u), handle=%p (expected %p)\n",
            label,
            message.c_str(),
            expected_message.c_str(),
            g_uncaught_calls,
            expected_calls,
            static_cast<void *>(g_last_handle),
            static_cast<void *>(expected_handle));
    }
    lean_dec(result);
    return ok;
}

lean_object * mk_test_ctor(unsigned tag, unsigned num_objs, unsigned scalar_size = 0) {
    lean_object * obj = lean_alloc_ctor(tag, num_objs, scalar_size);
    for (unsigned i = 0; i < num_objs; ++i) {
        lean_ctor_set(obj, i, lean_box(0));
    }
    return obj;
}

} // namespace

extern "C" void vir_js_uncaught(b_lean_obj_arg handle) {
    ++g_uncaught_calls;
    g_last_handle = handle;
}

extern "C" lean_obj_res vir_runtime_rethrow(b_lean_obj_arg handle);

int main() {
    std::string const invalid = "invalid runtime failure representation";
    bool ok = true;

    // Scalar payloads must be rejected before inspecting heap headers.
    ok = check_runtime_error("scalar 0", lean_box(0), invalid, 0) && ok;
    ok = check_runtime_error("scalar 1", lean_box(1), invalid, 0) && ok;

    // Non-constructor heap objects must be rejected before reading ctor fields.
    ok = check_runtime_error("string non-ctor", lean_mk_string("not a ctor"), invalid, 0) && ok;
    ok = check_runtime_error("array non-ctor", lean_alloc_array(0, 0), invalid, 0) && ok;

    // Empty constructors (including scalar-only) and multi-object constructors
    // must be rejected without invoking vir_js_uncaught.
    ok = check_runtime_error("tag 0 empty", mk_test_ctor(0, 0), invalid, 0) && ok;
    ok = check_runtime_error("tag 1 empty", mk_test_ctor(1, 0), invalid, 0) && ok;
    ok = check_runtime_error("tag 1 scalar-only", mk_test_ctor(1, 0, sizeof(uint64_t)), invalid, 0) && ok;
    ok = check_runtime_error("tag 0 two-obj", mk_test_ctor(0, 2), invalid, 0) && ok;
    ok = check_runtime_error("tag 1 two-obj", mk_test_ctor(1, 2), invalid, 0) && ok;
    ok = check_runtime_error("tag 2 one-obj", mk_test_ctor(2, 1), invalid, 0) && ok;
    ok = check_runtime_error("tag 2 two-obj", mk_test_ctor(2, 2), invalid, 0) && ok;

    // A Lean error must carry a String message.
    lean_object * nat_payload = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(nat_payload, 0, lean_box(7));
    ok = check_runtime_error("tag 0 scalar payload", nat_payload, invalid, 0) && ok;
    lean_object * io_payload = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(io_payload, 0, lean_mk_io_user_error(lean_mk_string("io boom")));
    ok = check_runtime_error("tag 0 IO.Error payload", io_payload, invalid, 0) && ok;

    // Valid one-field Error.js reports once with the inner handle borrowed.
    lean_object * sentinel = lean_mk_string("js-handle-sentinel");
    lean_inc(sentinel);
    lean_object * js_failure = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(js_failure, 0, sentinel);
    ok = check_runtime_error("valid js failure", js_failure, "uncaught JavaScript exception", 1, sentinel) && ok;
    if (lean_internal_get_rc(sentinel) != 1) {
        fprintf(stderr, "io_error_test failed: sentinel rc=%d after js failure\n", lean_internal_get_rc(sentinel));
        ok = false;
    }

    // Valid one-field Error.lean returns its message without reporting JS.
    lean_object * lean_failure = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(lean_failure, 0, lean_mk_string("lean boom"));
    ok = check_runtime_error("valid lean failure", lean_failure, "lean boom", 0) && ok;

    // Direct native RuntimeM.run escape reports once and returns an IO error.
    g_uncaught_calls = 0;
    g_last_handle = nullptr;
    lean_object * rethrow_result = vir_runtime_rethrow(sentinel);
    std::string const rethrow_msg =
        lean::vir::io_result_error_message(rethrow_result, lean::vir::call_effect::io);
    if (rethrow_msg != "uncaught JavaScript exception" ||
        g_uncaught_calls != 1 ||
        g_last_handle != sentinel ||
        lean_internal_get_rc(sentinel) != 1) {
        fprintf(stderr, "io_error_test failed: vir_runtime_rethrow check mismatch\n");
        ok = false;
    }
    lean_dec(rethrow_result);
    lean_dec(sentinel);

    if (!ok) {
        return 1;
    }
    puts("runtime io_error layout guard and reporting ok");
    return 0;
}
