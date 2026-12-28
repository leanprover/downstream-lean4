/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include "package_ir_builders.h"
#include "vir_interpreter_abi.h"

#include <initializer_list>

namespace lean {
extern "C" obj_res lean_name_mk_string(obj_arg prefix, obj_arg suffix);
extern "C" obj_res lean_name_mk_numeral(obj_arg prefix, obj_arg suffix);
}

namespace lean::vir::package_ir {
namespace {

static object * mk_ctor(unsigned tag, std::initializer_list<object *> fields, unsigned scalar_size = 0) {
    object * obj = lean_alloc_ctor(tag, fields.size(), scalar_size);
    unsigned idx = 0;
    for (object * field : fields) {
        lean_ctor_set(obj, idx, field);
        idx++;
    }
    return obj;
}

static object * mk_nat(size_t n) {
    return lean_usize_to_nat(n);
}

static void set_bool_scalar(object * obj, size_t object_fields, size_t scalar_index, bool value) {
    lean_ctor_set_uint8(
        obj,
        object_fields * sizeof(void *) + scalar_index * sizeof(uint8_t),
        value ? 1 : 0);
}

static object * mk_refcount_body(
    unsigned tag,
    size_t var,
    size_t amount,
    bool maybe_scalar,
    bool persistent,
    object * cont) {
    object * obj = mk_ctor(tag, { mk_nat(var), mk_nat(amount), cont }, 2 * sizeof(uint8_t));
    set_bool_scalar(obj, 3, 0, maybe_scalar);
    set_bool_scalar(obj, 3, 1, persistent);
    return obj;
}

}

object * mk_name_str(object * prefix, object * part) {
    return lean_name_mk_string(prefix, part);
}

object * mk_name_num(object * prefix, object * value) {
    return lean_name_mk_numeral(prefix, value);
}

object * mk_array(std::vector<object *> const & fields) {
    object * array = lean_alloc_array(fields.size(), fields.size());
    size_t idx = 0;
    for (object * field : fields) {
        lean_array_set_core(array, idx, field);
        idx++;
    }
    return array;
}

object * mk_arg_var(size_t var) {
    return mk_ctor(0, { mk_nat(var) });
}

object * mk_arg_erased() {
    return lean_box(1);
}

object * mk_lit_num(object * value) {
    object * lit_val = mk_ctor(0, { value });
    return mk_ctor(11, { lit_val });
}

object * mk_lit_num(size_t value) {
    return mk_lit_num(mk_nat(value));
}

object * mk_lit_str(object * value) {
    object * lit_val = mk_ctor(1, { value });
    return mk_ctor(11, { lit_val });
}

object * mk_lit_float(uint64_t bits) {
    object * lit_val = lean_alloc_ctor(3, 0, sizeof(uint64_t));
    lean_ctor_set_uint64(lit_val, 0, bits);
    return mk_ctor(11, { lit_val });
}

object * mk_lit_float32(uint32_t bits) {
    object * lit_val = lean_alloc_ctor(4, 0, sizeof(uint32_t));
    lean_ctor_set_uint32(lit_val, 0, bits);
    return mk_ctor(11, { lit_val });
}

object * mk_ctor_info(object * n, size_t tag, size_t size, size_t usize, size_t ssize) {
    return mk_ctor(0, { n, mk_nat(tag), mk_nat(size), mk_nat(usize), mk_nat(ssize) });
}

object * mk_ctor_expr(object * ctor_info, object * args) {
    return mk_ctor(0, { ctor_info, args });
}

object * mk_reset(size_t n, size_t var) {
    return mk_ctor(1, { mk_nat(n), mk_nat(var) });
}

object * mk_reuse(size_t var, object * ctor_info, bool update_header, object * args) {
    object * obj = mk_ctor(2, { mk_nat(var), ctor_info, args }, sizeof(uint8_t));
    set_bool_scalar(obj, 3, 0, update_header);
    return obj;
}

object * mk_proj(size_t idx, size_t var) {
    return mk_ctor(3, { mk_nat(idx), mk_nat(var) });
}

object * mk_uproj(size_t idx, size_t var) {
    return mk_ctor(4, { mk_nat(idx), mk_nat(var) });
}

object * mk_sproj(size_t idx, size_t offset, size_t var) {
    return mk_ctor(5, { mk_nat(idx), mk_nat(offset), mk_nat(var) });
}

object * mk_fap(object * fn, object * args) {
#if VIR_IR_APP_MOD_LOOKUPS
    return mk_ctor(6, { fn, args, lean_box(0) });
#else
    return mk_ctor(6, { fn, args });
#endif
}

object * mk_pap(object * fn, object * args) {
#if VIR_IR_APP_MOD_LOOKUPS
    return mk_ctor(7, { fn, args, lean_box(0) });
#else
    return mk_ctor(7, { fn, args });
#endif
}

object * mk_ap(size_t var, object * args) {
    return mk_ctor(8, { mk_nat(var), args });
}

object * mk_box(type t, size_t var) {
    return mk_ctor(9, { lean_box(static_cast<unsigned>(t)), mk_nat(var) });
}

object * mk_unbox(size_t var) {
    return mk_ctor(10, { mk_nat(var) });
}

object * mk_is_shared(size_t var) {
    return mk_ctor(12, { mk_nat(var) });
}

object * mk_param(size_t var, type t, bool borrow) {
    object * obj = mk_ctor(0, { mk_nat(var), lean_box(static_cast<unsigned>(t)) }, sizeof(uint8_t));
    set_bool_scalar(obj, 2, 0, borrow);
    return obj;
}

object * mk_ctor_alt(object * ctor_info, object * body) {
    return mk_ctor(0, { ctor_info, body });
}

object * mk_default_alt(object * body) {
    return mk_ctor(1, { body });
}

object * mk_vdecl(size_t var, type var_type, object * expr, object * cont) {
    return mk_ctor(0, { mk_nat(var), lean_box(static_cast<unsigned>(var_type)), expr, cont });
}

object * mk_jdecl(size_t jp, object * params, object * body, object * cont) {
    return mk_ctor(1, { mk_nat(jp), params, body, cont });
}

object * mk_set(size_t target, size_t idx, object * arg, object * cont) {
    return mk_ctor(2, { mk_nat(target), mk_nat(idx), arg, cont });
}

object * mk_set_tag(size_t target, size_t tag, object * cont) {
    return mk_ctor(3, { mk_nat(target), mk_nat(tag), cont });
}

object * mk_uset(size_t target, size_t idx, size_t source, object * cont) {
    return mk_ctor(4, { mk_nat(target), mk_nat(idx), mk_nat(source), cont });
}

object * mk_sset(size_t target, size_t idx, size_t offset, size_t source, type t, object * cont) {
    return mk_ctor(5, { mk_nat(target), mk_nat(idx), mk_nat(offset), mk_nat(source), lean_box(static_cast<unsigned>(t)), cont });
}

object * mk_inc(size_t var, size_t amount, bool maybe_scalar, bool persistent, object * cont) {
    return mk_refcount_body(6, var, amount, maybe_scalar, persistent, cont);
}

object * mk_dec(size_t var, size_t amount, bool maybe_scalar, bool persistent, object * cont) {
    return mk_refcount_body(7, var, amount, maybe_scalar, persistent, cont);
}

object * mk_del(size_t var, object * cont) {
    return mk_ctor(8, { mk_nat(var), cont });
}

object * mk_case(object * type_name, size_t var, type var_type, object * alts) {
    return mk_ctor(9, { type_name, mk_nat(var), lean_box(static_cast<unsigned>(var_type)), alts });
}

object * mk_ret(object * arg) {
    return mk_ctor(10, { arg });
}

object * mk_jmp(size_t jp, object * args) {
    return mk_ctor(11, { mk_nat(jp), args });
}

object * mk_unreachable() {
    return lean_box(12);
}

object * mk_fun_decl(object * fn, object * params, type result_type, object * body,
                    size_t max_jp, size_t max_var) {
    // DeclInfo now carries interpreter frame bounds as well as sorryDep?.
    // The decoder derives bounds from the declaration's parameters and body,
    // so packages need not transmit or trust a second copy of those facts.
    object * info = mk_ctor(0, { lean_box(0), mk_nat(max_jp), mk_nat(max_var) });
    return mk_ctor(0, { fn, params, lean_box(static_cast<unsigned>(result_type)), body, info });
}

object * mk_extern_decl(object * fn, object * params, type result_type) {
    // `ExternAttrData` is likewise erased to its single `entries` field. Package
    // lookup uses the static native registry, so reconstructed declarations use
    // the empty list here.
    object * extern_data = lean_box(0);
    return mk_ctor(1, { fn, params, lean_box(static_cast<unsigned>(result_type)), extern_data });
}

namespace {

bool host_object_type(type t) {
    return t == type::Object || t == type::TObject || t == type::Tagged;
}

bool host_erased_type(type t) {
    return t == type::Void || t == type::Irrelevant;
}

struct host_param {
    size_t var;
    type ir_type;
    bool borrow;
    size_t boxed_var = 0;
};

} // namespace

object_ref mk_host_dispatch_decl(object_ref const & dispatcher_name, size_t value_arity) {
    object_ref params(lean_alloc_array(value_arity + 1, value_arity + 1));
    lean_array_set_core(params.raw(), 0, mk_param(1, type::UInt32, false));
    for (size_t i = 0; i < value_arity; ++i) {
        lean_array_set_core(params.raw(), i + 1, mk_param(i + 2, type::Object, false));
    }
    return object_ref(mk_extern_decl(dispatcher_name.to_obj_arg(), params.steal(), type::Object));
}

object_ref mk_host_import_wrapper(object_ref const & declaration, object_ref const & dispatcher,
    uint32_t slot, size_t erased_prefix, size_t value_arity, bool is_io) {
    b_lean_obj_arg params_obj = lean_ctor_get(declaration.raw(), 1);
    type result_type = static_cast<type>(lean_unbox(lean_ctor_get(declaration.raw(), 2)));
    size_t argc = lean_array_size(params_obj);
    if (argc != erased_prefix + value_arity + (is_io ? 1 : 0) ||
        result_type == type::Struct || result_type == type::Union ||
        (is_io && !host_object_type(result_type))) return {};

    std::vector<host_param> params;
    params.reserve(argc);
    size_t max_var = 0;
    for (size_t i = 0; i < argc; ++i) {
        b_lean_obj_arg p = lean_array_get_core(params_obj, i);
        host_param param{
            lean_usize_of_nat(lean_ctor_get(p, 0)),
            static_cast<type>(lean_unbox(lean_ctor_get(p, 1))),
            lean_ctor_get_uint8(p, 2 * sizeof(void *)) != 0,
        };
        if (param.ir_type == type::Struct || param.ir_type == type::Union) return {};
        if (param.var > max_var) max_var = param.var;
        params.push_back(param);
    }
    if (max_var > SIZE_MAX - value_arity - 3) return {};

    size_t slot_var = ++max_var;
    object_ref args(lean_alloc_array(value_arity + 1, value_arity + 1));
    lean_array_set_core(args.raw(), 0, mk_arg_var(slot_var));
    size_t end = erased_prefix + value_arity;
    for (size_t i = erased_prefix; i < end; ++i) {
        auto & p = params[i];
        object * arg;
        if (host_object_type(p.ir_type)) {
            arg = mk_arg_var(p.var);
        } else if (host_erased_type(p.ir_type)) {
            arg = mk_arg_erased();
        } else {
            p.boxed_var = ++max_var;
            arg = mk_arg_var(p.boxed_var);
        }
        lean_array_set_core(args.raw(), i - erased_prefix + 1, arg);
    }

    size_t result_var = ++max_var;
    object_ref cont;
    if (host_object_type(result_type) || host_erased_type(result_type)) {
        cont = object_ref(mk_ret(mk_arg_var(result_var)));
    } else {
        size_t unboxed_var = ++max_var;
        cont = object_ref(mk_vdecl(unboxed_var, result_type, mk_unbox(result_var),
            mk_dec(result_var, 1, true, false, mk_ret(mk_arg_var(unboxed_var)))));
    }
    object_ref dispatcher_name(lean_ctor_get(dispatcher.raw(), 0), true);
    cont = object_ref(mk_vdecl(result_var, type::Object,
        mk_fap(dispatcher_name.steal(), args.steal()), cont.steal()));

    // Dispatch owns its boxed arguments. Preserve borrowed arguments and
    // release dropped owned object arguments before a pure call can trap.
    for (size_t i = argc; i-- > 0;) {
        auto const & p = params[i];
        if (i < erased_prefix || i >= end) {
            if (host_object_type(p.ir_type) && !p.borrow) {
                cont = object_ref(mk_dec(p.var, 1, true, false, cont.steal()));
            }
        } else if (p.boxed_var != 0) {
            cont = object_ref(mk_vdecl(p.boxed_var, type::Object, mk_box(p.ir_type, p.var), cont.steal()));
        } else if (host_object_type(p.ir_type) && p.borrow) {
            cont = object_ref(mk_inc(p.var, 1, true, false, cont.steal()));
        }
    }
    cont = object_ref(mk_vdecl(slot_var, type::UInt32, mk_lit_num(static_cast<size_t>(slot)), cont.steal()));
    object_ref name(lean_ctor_get(declaration.raw(), 0), true);
    object_ref original_params(params_obj, true);
    return object_ref(mk_fun_decl(name.steal(), original_params.steal(), result_type, cont.steal(), 0, max_var));
}

}
