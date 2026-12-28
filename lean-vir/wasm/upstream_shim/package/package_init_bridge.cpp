/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include "decl_provider.h"
#include "interpreter/lookup_args.h"

#include "library/elab_environment.h"
#include "runtime/object.h"
#include "util/name.h"

namespace lean {
namespace {

lean_obj_res mk_option_some_borrowed(b_lean_obj_arg value) {
    object * result = lean_alloc_ctor(1, 1, 0);
    lean_inc(value);
    lean_ctor_set(result, 0, value);
    return result;
}

optional<name> find_package_init_name_ref(name const & n) {
    if (b_lean_obj_res init_name = vir::find_package_init_name(n.raw())) {
        return optional<name>(name(init_name, true));
    }
    return optional<name>();
}

} // namespace

name const & get_uint32_name() {
    static name * n = nullptr;
    if (!n) {
        n = new name("UInt32");
    }
    return *n;
}

optional<name> get_init_fn_name_for(elab_environment const &, name const & n) {
    return find_package_init_name_ref(n);
}

} // namespace lean

// Keep the upstream interpreter's same-module initializer guard aligned with
// the package initializer table. Returning `none` here lets unreachable init
// globals be evaluated as ordinary constants if the init table misses them.
#if VIR_IR_APP_MOD_LOOKUPS
extern "C" lean_obj_res lean_ir_get_regular_init_fn_name_at(lean_obj_arg env, lean_obj_arg mod, lean_obj_arg n) {
    lean_obj_res result = lean_box(0);
    if (b_lean_obj_res init_name = lean::vir::find_package_init_name(n)) {
        result = lean::mk_option_some_borrowed(init_name);
    }
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(mod);
    lean::vir::release_lookup_arg(n);
    return result;
}

extern "C" lean_obj_res lean_ir_get_init_fn_name_at(lean_obj_arg env, lean_obj_arg mod, lean_obj_arg n) {
    lean_obj_res result = lean_box(0);
    if (b_lean_obj_res init_name = lean::vir::find_package_init_name(n)) {
        result = lean::mk_option_some_borrowed(init_name);
    }
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(mod);
    lean::vir::release_lookup_arg(n);
    return result;
}
#else
extern "C" lean_obj_res lean_get_regular_init_fn_name_for(lean_obj_arg env, lean_obj_arg n) {
    lean_obj_res result = lean_box(0);
    if (b_lean_obj_res init_name = lean::vir::find_package_init_name(n)) {
        result = lean::mk_option_some_borrowed(init_name);
    }
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(n);
    return result;
}
#endif

