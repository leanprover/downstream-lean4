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
#include "util/name.h"

extern "C" lean_obj_res vir_js_call_objects(uint32_t slot, lean_object ** argv, uint32_t argc);

namespace {

lean_obj_res failed_dispatch(bool is_io) {
    // A pure call cannot continue with a placeholder. The JS boundary retires
    // the instance. IO must report an error so Lean bind stops the continuation.
    if (!is_io) __builtin_trap();
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("JavaScript host import failed")));
}

template <typename... Args>
lean_obj_res dispatch(lean_obj_arg boxed_slot, Args... args) {
    uint32_t slot = lean_unbox_uint32(boxed_slot);
    lean_dec(boxed_slot);
    std::array<lean_object *, sizeof...(Args)> argv{{args...}};
    bool is_io = lean::vir::host_import_is_io(slot);
    lean_obj_res result = nullptr;
    if (lean::vir::host_import_value_arity(slot) == argv.size()) {
        result = vir_js_call_objects(slot, argv.data(), argv.size());
    }
    for (lean_obj_arg arg : argv) lean_dec(arg);
    if (result == nullptr) return failed_dispatch(is_io);
    return is_io ? lean_io_result_mk_ok(result) : result;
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

// The wire format caps each name numeral at UINT32_MAX.
constexpr unsigned long long dispatch_name_base = static_cast<unsigned long long>(UINT32_MAX) + 1;

} // namespace

namespace lean::vir {

name mk_host_dispatch_name(uint32_t arity) {
    return name(name(), nat(dispatch_name_base + arity));
}

std::optional<size_t> host_dispatch_arity(name const & n) {
    if (!n.is_numeral() || !n.is_atomic()) return std::nullopt;
    static nat const first(dispatch_name_base);
    static nat const last(dispatch_name_base + max_host_import_arity);
    nat const & numeral = n.get_numeral();
    if (numeral < first || numeral > last) return std::nullopt;
    return (numeral - first).get_small_value();
}

char const * host_dispatch_stem_for_name(name const & n) {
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
