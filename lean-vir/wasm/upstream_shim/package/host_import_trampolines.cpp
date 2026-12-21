/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include "decl_provider.h"
#include "host_import_limits.h"

#include <array>
#include <string>
#include <utility>

#include "runtime/io.h"
#include "runtime/object.h"

extern "C" lean_obj_res vir_js_call_objects(uint32_t slot, lean_object ** argv, uint32_t argc, lean_object ** exception);

namespace {

using lean::vir::call_effect;
using lean::vir::runtime_failure;

// Js.Exception and Js.Any are unboxed views of the rooted handle.
lean_obj_res runtime_error(runtime_failure tag, lean_obj_arg payload) {
    auto error = lean_alloc_ctor(static_cast<unsigned>(tag), 1, 0);
    lean_ctor_set(error, 0, payload);
    return lean_io_result_mk_error(error);
}

lean_obj_res failed_dispatch(call_effect effect) {
    // A pure call cannot continue with a placeholder. The JS boundary retires
    // the instance. IO must report an error so Lean bind stops the continuation.
    if (effect == call_effect::pure) __builtin_trap();
    auto error = lean_mk_io_user_error(lean_mk_string("JavaScript host import failed"));
    return effect == call_effect::runtime
        ? runtime_error(runtime_failure::io, error)
        : lean_io_result_mk_error(error);
}

template <typename... Args>
lean_obj_res dispatch(lean_obj_arg boxed_slot, Args... args) {
    uint32_t slot = lean_unbox_uint32(boxed_slot);
    lean_dec(boxed_slot);
    std::array<lean_object *, sizeof...(Args)> argv{{args...}};
    auto effect = lean::vir::host_import_effect(slot, argv.size());
    // Each invocation owns its own exception slot, including reentrant calls.
    // JS writes it only after successful rollback and resource acquisition.
    lean_object * exception = nullptr;
    auto result = vir_js_call_objects(slot, argv.data(), argv.size(),
        effect == call_effect::runtime ? &exception : nullptr);
    for (lean_obj_arg arg : argv) lean_dec(arg);
    if (result != nullptr) return effect == call_effect::pure ? result : lean_io_result_mk_ok(result);
    if (exception != nullptr) return runtime_error(runtime_failure::js, exception);
    return failed_dispatch(effect);
}

// Expand one boxed argument per JS value, in addition to the boxed slot.
template <size_t>
using dispatch_arg = lean_obj_arg;

template <size_t... Indices>
lean_obj_res dispatch_entry(lean_obj_arg slot, dispatch_arg<Indices>... args) {
    return dispatch(slot, args...);
}

template <size_t... Indices>
void * dispatch_address(std::index_sequence<Indices...>) {
    return reinterpret_cast<void *>(dispatch_entry<Indices...>);
}

struct host_dispatch_symbol {
    std::string stem;
    std::string boxed;
    void * address;
};

template <size_t Arity>
host_dispatch_symbol make_dispatch_symbol() {
    std::string stem = "vir_js_dispatch_" + std::to_string(Arity);
    return {stem, stem + "___boxed", dispatch_address(std::make_index_sequence<Arity>{})};
}

template <size_t... Arities>
auto make_dispatch_symbols(std::index_sequence<Arities...>) {
    return std::array{make_dispatch_symbol<Arities>()...};
}

auto const & dispatch_symbols() {
    static auto const symbols =
        make_dispatch_symbols(std::make_index_sequence<lean::vir::max_host_import_arity + 1>{});
    return symbols;
}

} // namespace

namespace lean::vir {

char const * host_dispatch_stem_for_name(name const & n) {
    // The prepared package supplies the identities of its installed dispatchers.
    auto arity = host_dispatch_arity(n);
    return arity ? dispatch_symbols()[*arity].stem.c_str() : nullptr;
}

void * find_host_dispatch_symbol(char const * symbol) {
    for (auto const & entry : dispatch_symbols()) {
        if (entry.boxed == symbol) return entry.address;
    }
    return nullptr;
}

} // namespace lean::vir
