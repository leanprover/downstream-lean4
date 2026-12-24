/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include "package_ir_builders.h"
#include "vir_interpreter_abi.h"

#include <stdio.h>

namespace {

bool has_erased_none_field(lean::object * decl, size_t field, char const * label) {
    lean::object * value = lean_ctor_get(decl, field);
    if (!lean_is_scalar(value) || lean_unbox(value) != 0) {
        fprintf(stderr, "%s must be represented directly by its one erased field\n", label);
        return false;
    }
    return true;
}

#if VIR_IR_APP_MOD_LOOKUPS
bool has_anonymous_name_field(lean::object * expr, size_t field, char const * label) {
    lean::object * value = lean_ctor_get(expr, field);
    if (!lean_is_scalar(value) || lean_unbox(value) != 0) {
        fprintf(stderr, "%s must be represented as Name.anonymous\n", label);
        return false;
    }
    return true;
}
#endif

} // namespace

int main() {
    using lean::ir::type;
    using namespace lean::vir::package_ir;

    // Builders consume their prefix. Keep one caller reference to verify
    // the generated Name provider owns exactly the transferred reference.
    lean::object * prefix = mk_name_str(lean_box(0), lean_mk_string("Prefix"));
    lean_inc(prefix);
    lean::object * named = mk_name_str(prefix, lean_mk_string("suffix"));
    bool names_ok = lean_internal_get_rc(prefix) == 2;
    lean_dec(named);
    names_ok = names_ok && lean_internal_get_rc(prefix) == 1;
    lean_inc(prefix);
    named = mk_name_num(prefix, lean_box(42));
    names_ok = names_ok && lean_internal_get_rc(prefix) == 2;
    lean_dec(named);
    names_ok = names_ok && lean_internal_get_rc(prefix) == 1;
    lean_dec(prefix);
    if (!names_ok) {
        fputs("Name builders must transfer child ownership exactly once\n", stderr);
        return 1;
    }

    lean::object * fdecl = mk_fun_decl(
        lean_box(0),
        lean_alloc_array(0, 0),
        type::Object,
        mk_unreachable(), 3, 7);
    lean::object * info = lean_ctor_get(fdecl, 4);
    bool ok = !lean_is_scalar(info) && lean_ctor_num_objs(info) == 3;
    if (ok) {
        ok = has_erased_none_field(info, 0, "DeclInfo.sorryDep?") &&
            lean_unbox(lean_ctor_get(info, 1)) == 3 &&
            lean_unbox(lean_ctor_get(info, 2)) == 7;
    }
    if (!ok) fputs("DeclInfo must retain sorryDep?, maxJp and maxVar in upstream field order\n", stderr);
    lean_dec(fdecl);

    lean::object * extern_decl = mk_extern_decl(
        lean_box(0),
        lean_alloc_array(0, 0),
        type::Object);
    ok = has_erased_none_field(extern_decl, 3, "ExternAttrData.entries") && ok;
    lean_dec(extern_decl);

    size_t const expected_app_fields = VIR_IR_APP_MOD_LOOKUPS ? 3 : 2;
    lean::object * fap = mk_fap(lean_box(0), lean_alloc_array(0, 0));
    bool app_ok = lean_obj_tag(fap) == 6 && lean_ctor_num_objs(fap) == expected_app_fields;
#if VIR_IR_APP_MOD_LOOKUPS
    app_ok = app_ok && has_anonymous_name_field(fap, 2, "Expr.fap.mod");
#endif
    lean_dec(fap);
    lean::object * pap = mk_pap(lean_box(0), lean_alloc_array(0, 0));
    app_ok = app_ok && lean_obj_tag(pap) == 7 && lean_ctor_num_objs(pap) == expected_app_fields;
#if VIR_IR_APP_MOD_LOOKUPS
    app_ok = app_ok && has_anonymous_name_field(pap, 2, "Expr.pap.mod");
#endif
    lean_dec(pap);
    if (!app_ok) {
        fputs("Expr.fap/Expr.pap must match the active Lean IR constructor layout\n", stderr);
        ok = false;
    }

    uint64_t const f64_bits = UINT64_C(0x8000000000000000);
    lean::object * f64_expr = mk_lit_float(f64_bits);
    lean::object * f64_val = lean_ctor_get(f64_expr, 0);
    bool lit_ok = lean_obj_tag(f64_expr) == 11 && lean_ctor_num_objs(f64_expr) == 1 &&
        !lean_is_scalar(f64_val) && lean_obj_tag(f64_val) == 3 &&
        lean_ctor_num_objs(f64_val) == 0 && lean_ctor_get_uint64(f64_val, 0) == f64_bits;
    lean_dec(f64_expr);

    uint32_t const f32_bits = UINT32_C(0xbf800000);
    lean::object * f32_expr = mk_lit_float32(f32_bits);
    lean::object * f32_val = lean_ctor_get(f32_expr, 0);
    lit_ok = lit_ok && lean_obj_tag(f32_expr) == 11 && lean_ctor_num_objs(f32_expr) == 1 &&
        !lean_is_scalar(f32_val) && lean_obj_tag(f32_val) == 4 &&
        lean_ctor_num_objs(f32_val) == 0 && lean_ctor_get_uint32(f32_val, 0) == f32_bits;
    lean_dec(f32_expr);
    if (!lit_ok) {
        fputs("LitVal.float/LitVal.float32 must match the Lean IR scalar constructor layout\n", stderr);
        ok = false;
    }

    if (!ok) {
        return 1;
    }
    puts("package IR declaration/frame-bound and extern layout ok");
    return 0;
}
