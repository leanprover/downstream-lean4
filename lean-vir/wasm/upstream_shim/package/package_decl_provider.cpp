/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include "decl_provider.h"
#include "host_import_limits.h"
#include "interpreter/interpreter_bridge.h"
#include "package_binary_reader.h"
#include "package_decl_provider_types.h"
#include "package_ir_builders.h"
#include "runtime/name_identity.h"
#include "runtime/name_utils.h"
#include "runtime/exception.h"
#include "runtime/io_error.h"
#include "runtime/native_symbol_lookup.h"

#include <stddef.h>
#include <stdint.h>

#include <array>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "util/name.h"
#include "util/name_hash_map.h"

namespace lean::vir {
namespace {

using host_dispatch_decls = std::array<object_ref, max_host_import_arity + 1>;

enum class package_phase { idle, appending, prepared, initializing, ready, failed, retired };

struct package_state {
    // Declaration slices borrow this storage until the interpreter is reset.
    std::vector<std::unique_ptr<package_ir_storage>> members;
    // Reuse the decoder's owned records and cleanup for the aggregate package.
    decoded_ir_package records;
    std::unique_ptr<name_hash_map<uint32_t>> decl_index;
    std::unique_ptr<name_hash_map<uint32_t>> boxed_decl_index;
    // One declaration index per public export; slots are 1-based indices here.
    std::vector<uint32_t> call_decl_indices;
    host_dispatch_decls dispatchers;
    package_phase phase = package_phase::idle;
    std::string last_error;

    void clear() {
        // Retire cached declarations and evaluated nullary values before their
        // owning package records. Preserve the diagnostic across rollback.
        reset_package_interpreter();
        clear_package_interpreter_globals();
        decl_index.reset();
        boxed_decl_index.reset();
        call_decl_indices.clear();
        dispatchers = {};
        records.clear();
        members.clear();
        phase = package_phase::idle;
    }
};

static package_state g_package;

static std::string lean_name_string(object * value) {
    name n(value, true);
    return lean::name_to_string(n);
}

static bool build_decl_indices() {
    g_package.decl_index = std::make_unique<name_hash_map<uint32_t>>();
    g_package.boxed_decl_index = std::make_unique<name_hash_map<uint32_t>>();
    g_package.decl_index->reserve(g_package.records.entries.size());
    g_package.boxed_decl_index->reserve(g_package.records.entries.size());

    for (size_t i = 0; i < g_package.records.entries.size(); i++) {
        decl_entry const & entry = g_package.records.entries[i];
        uint32_t index = static_cast<uint32_t>(i);
        if (!g_package.decl_index->emplace(name(entry.name.raw(), true), index).second) {
            g_package.last_error = "duplicate IR declaration `" + lean_name_string(entry.name.raw()) +
                "` while building package index";
            return false;
        }
        if (entry.boxed_base &&
            !g_package.boxed_decl_index->emplace(name(entry.boxed_base->raw(), true), index).second) {
            g_package.last_error = "duplicate boxed IR declaration base `" +
                lean_name_string(entry.boxed_base->raw()) + "` while building package index";
            return false;
        }
    }
    return true;
}

// Without this check, an extern missing from this runtime is reported only
// when the interpreter first calls it, by trapping the instance.
static bool validate_extern_implementations() {
    for (decl_entry const & entry : g_package.records.entries) {
        if (entry.is_extern && !has_native_implementation(name(entry.name.raw(), true))) {
            g_package.last_error = "IR declaration `" + lean_name_string(entry.name.raw()) +
                "` is an extern with no native implementation in this runtime";
            return false;
        }
    }
    return true;
}

static decl_entry const * find_indexed_decl(
    name_hash_map<uint32_t> const * index,
    object * n) {
    if (index == nullptr) return nullptr;
    auto found = index->find(name(n, true));
    if (found == index->end() || found->second >= g_package.records.entries.size()) {
        return nullptr;
    }
    return &g_package.records.entries[found->second];
}

static object * lookup_ir_decl(decl_entry const * entry) {
    if (entry == nullptr) return nullptr;
    std::string error;
    if (auto decl = materialize_ir_decl(*entry, error)) return decl;
    // Do not turn malformed IR into a miss that can reach the native resolver.
    // The existing interpreter exception path retires a Wasm instance.
    throw exception("invalid IR declaration `" + lean_name_string(entry->name.raw()) + "`: " + error);
}

static bool build_call_table() {
    std::vector<uint32_t> indices;
    indices.reserve(g_package.records.export_summaries.size());
    for (export_call_summary_entry const & summary : g_package.records.export_summaries) {
        decl_entry const * entry = find_indexed_decl(g_package.boxed_decl_index.get(), summary.name.raw());
        if (entry == nullptr) {
            entry = find_indexed_decl(g_package.decl_index.get(), summary.name.raw());
            if (entry == nullptr || entry->boxed_base) {
                g_package.last_error = "interface export `" + lean_name_string(summary.name.raw()) +
                    "` has no IR declaration";
                return false;
            }
            if (summary.needs_boxed_wasm32_boundary) {
                g_package.last_error = "interface export `" + lean_name_string(summary.name.raw()) +
                    "` requires a boxed IR declaration";
                return false;
            }
        }
        indices.push_back(static_cast<uint32_t>(entry - g_package.records.entries.data()));
    }
    g_package.call_decl_indices = std::move(indices);
    return true;
}

static nat select_host_dispatch_base() {
    // Find a free block without narrowing any package Name numeral. After a
    // collision, the next possible start is immediately after that name.
    nat base(1ULL << 32);
    for (size_t arity = 0; arity <= max_host_import_arity;) {
        nat candidate = base + nat(arity);
        name n(name(), candidate);
        if (g_package.decl_index->find(n) != g_package.decl_index->end() ||
            g_package.boxed_decl_index->find(n) != g_package.boxed_decl_index->end()) {
            base = candidate + nat(1);
            arity = 0;
        } else {
            ++arity;
        }
    }
    return base;
}

static bool install_host_import_wrappers(host_dispatch_decls & dispatchers) {
    using namespace package_ir;
    if (g_package.records.host_imports.empty()) return true;
    nat base = select_host_dispatch_base();
    std::vector<std::pair<uint32_t, object_ref>> wrappers;
    wrappers.reserve(g_package.records.host_imports.size());
    for (size_t slot = 0; slot < g_package.records.host_imports.size(); ++slot) {
        host_import_entry const & host = g_package.records.host_imports[slot];
        uint32_t world_args = host.effect != call_effect::pure ? 1 : 0;
        if (host.erased_prefix_args > host.arity || host.arity - host.erased_prefix_args < world_args) {
            g_package.last_error = "JavaScript host import `" + lean_name_string(host.name.raw()) +
                "` has invalid erased-prefix/world argument counts";
            return false;
        }
        uint32_t arity = host.arity - host.erased_prefix_args - world_args;
        if (arity > max_host_import_arity) {
            g_package.last_error = "JavaScript host import `" + lean_name_string(host.name.raw()) +
                "` has value arity " + std::to_string(arity) +
                "; limit is " + std::to_string(max_host_import_arity);
            return false;
        }
        if (host.arity == 0) {
            g_package.last_error = "nullary JavaScript host import `" + lean_name_string(host.name.raw()) +
                "` is unsupported; use an explicit Unit argument or RuntimeM result";
            return false;
        }
        auto found = g_package.decl_index->find(name(host.name.raw(), true));
        if (found == g_package.decl_index->end() || !g_package.records.entries[found->second].is_extern) {
            g_package.last_error = "JavaScript host import `" + lean_name_string(host.name.raw()) +
                "` has no matching external IR declaration";
            return false;
        }
        auto & dispatcher = dispatchers[arity];
        if (lean_is_scalar(dispatcher.raw())) {
            dispatcher = mk_host_dispatch_decl(name(name(), base + nat(arity)), arity);
        }
        auto const & decl = g_package.records.entries[found->second];
        if (lean_array_size(lean_ctor_get(decl.decl.raw(), 1)) != host.arity) {
            g_package.last_error = "JavaScript host import `" + lean_name_string(host.name.raw()) +
                "` does not match the external IR arity";
            return false;
        }
        object_ref wrapper = mk_host_import_wrapper(decl.decl, dispatcher, static_cast<uint32_t>(slot),
            host.erased_prefix_args, arity, host.effect != call_effect::pure);
        if (lean_is_scalar(wrapper.raw())) {
            g_package.last_error = "JavaScript host import `" + lean_name_string(host.name.raw()) +
                "` has unsupported external IR types";
            return false;
        }
        wrappers.emplace_back(found->second, std::move(wrapper));
    }
    for (auto & [index, wrapper] : wrappers) {
        auto & decl = g_package.records.entries[index];
        decl.decl = std::move(wrapper);
        decl.is_extern = false;
    }
    return true;
}

template <typename T>
static bool validate_named_entries(
    std::vector<T> const & existing,
    std::vector<T> const & decoded,
    char const * label) {
    name_hash_map<bool> names;
    names.reserve(existing.size() + decoded.size());
    for (T const & entry : existing) {
        names.emplace(name(entry.name.raw(), true), false);
    }
    for (T const & entry : decoded) {
        auto inserted = names.emplace(name(entry.name.raw(), true), true);
        if (!inserted.second) {
            g_package.last_error = std::string("duplicate ") + label + " `" +
                lean_name_string(entry.name.raw()) + "`" +
                (inserted.first->second ? " in one package-set member" :
                                          " across package-set members");
            return false;
        }
    }
    return true;
}

static bool validate_decoded_package(decoded_ir_package const & decoded) {
    if (!validate_named_entries(g_package.records.entries, decoded.entries, "IR declaration") ||
        !validate_named_entries(g_package.records.init_entries, decoded.init_entries, "initializer global") ||
        !validate_named_entries(g_package.records.host_imports, decoded.host_imports, "JavaScript host import") ||
        !validate_named_entries(
            g_package.records.export_summaries, decoded.export_summaries, "interface export summary")) {
        return false;
    }

    if (decoded.host_imports.size() > UINT32_MAX - g_package.records.host_imports.size()) {
        g_package.last_error = "IR package set exceeds the uint32 JavaScript slot range";
        return false;
    }
    return true;
}

template <typename T>
static void append_owned_entries(std::vector<T> & target, std::vector<T> & source) {
    for (T & entry : source) {
        target.push_back(std::move(entry));
    }
    source.clear();
}

static bool append_decoded_package(decoded_ir_package & decoded) {
    if (!validate_decoded_package(decoded)) {
        return false;
    }

    g_package.members.push_back(std::move(decoded.storage));
    append_owned_entries(g_package.records.entries, decoded.entries);
    append_owned_entries(g_package.records.init_entries, decoded.init_entries);
    append_owned_entries(g_package.records.host_imports, decoded.host_imports);
    append_owned_entries(g_package.records.export_summaries, decoded.export_summaries);
    g_package.records.interface_manifest = std::move(decoded.interface_manifest);
    g_package.records.format_version = decoded.format_version;
    return true;
}

static bool append_package_state(uint8_t const * data, size_t size) {
    g_package.last_error.clear();
    decoded_ir_package decoded;
    if (!decode_ir_package(data, size, decoded, g_package.last_error)) {
        return false;
    }
    return append_decoded_package(decoded);
}

class scoped_io_initializing {
    uint8_t m_old_value;

public:
    scoped_io_initializing():
        m_old_value(vir_get_io_initializing()) {
        vir_set_io_initializing(1);
    }

    ~scoped_io_initializing() {
        vir_set_io_initializing(m_old_value);
    }
};

static bool run_init_global(init_global_entry const & entry) {
    object * result = run_package_interpreter_initializer(entry.name.raw(), entry.init_name.raw());
    if (lean_io_result_is_ok(result)) {
        lean_dec(result);
        return true;
    }

    name global_name(entry.name.raw(), true);
    name init_name(entry.init_name.raw(), true);
    std::string detail = io_result_error_message(result, call_effect::io);
    g_package.last_error =
        "initializer failed for `" + lean::name_to_string(global_name) +
        "` via `" + lean::name_to_string(init_name) + "`";
    if (!detail.empty()) {
        g_package.last_error += ": ";
        g_package.last_error += detail;
    }
    lean_dec(result);
    return false;
}

static bool run_package_initializers_state() {
    if (g_package.records.init_entries.empty()) {
        return true;
    }

    ensure_ir_interpreter_initialized();
    scoped_io_initializing scope;
    for (init_global_entry const & entry : g_package.records.init_entries) {
        if (!run_init_global(entry)) {
            return false;
        }
    }
    return true;
}

static decl_entry const * package_entry_for_call_slot(uint32_t slot) {
    if (slot == 0 || slot > g_package.call_decl_indices.size()) {
        return nullptr;
    }
    return &g_package.records.entries[g_package.call_decl_indices[slot - 1]];
}

static object * package_entry_call_name(decl_entry const & entry) {
    return entry.boxed_base ? entry.boxed_base->raw() : entry.name.raw();
}

static export_call_summary_entry const * package_call_summary_entry(uint32_t slot) {
    if (slot == 0 || slot > g_package.call_decl_indices.size()) {
        return nullptr;
    }
    return &g_package.records.export_summaries[slot - 1];
}

} // namespace

void clear_loaded_package() {
    // A failed initializer can publish closures/handles and persistent globals.
    // Keep their generation intact until the entire Wasm instance is discarded.
    if (g_package.phase == package_phase::retired) return;
    if (g_package.phase == package_phase::initializing) {
        g_package.last_error = "IR package set is initializing";
        return;
    }
    g_package.clear();
}

bool begin_package_set() {
    if (g_package.phase == package_phase::retired) {
        g_package.last_error = "IR package initialization failed; create a fresh runtime";
        return false;
    }
    if (g_package.phase == package_phase::initializing) {
        g_package.last_error = "IR package set is initializing";
        return false;
    }
    g_package.last_error.clear();
    g_package.clear();
    // This WASI boundary does not rely on global C++ constructors. Hash maps
    // need their constructor (not just zeroed storage) for max_load_factor.
    g_package.phase = package_phase::appending;
    return true;
}

bool append_package(uint8_t const * data, size_t size) {
    if (g_package.phase != package_phase::appending) {
        g_package.last_error = "IR package set is not open";
        return false;
    }
    return append_package_state(data, size);
}

bool prepare_package_set() {
    g_package.last_error.clear();
    if (g_package.phase != package_phase::appending) {
        g_package.last_error = "IR package set is not open";
        return false;
    }
    if (g_package.members.empty()) {
        g_package.last_error = "IR package set contains no packages";
        return false;
    }
    g_package.phase = package_phase::failed;
    host_dispatch_decls dispatchers;
    if (!build_decl_indices() || !install_host_import_wrappers(dispatchers) ||
        !validate_extern_implementations() || !build_call_table()) {
        return false;
    }
    g_package.dispatchers = std::move(dispatchers);
    g_package.phase = package_phase::prepared;
    return true;
}

bool finish_package_set() {
    g_package.last_error.clear();
    if (g_package.phase != package_phase::prepared) {
        g_package.last_error = "IR package set is not prepared";
        return false;
    }
    g_package.phase = package_phase::initializing;
    if (!run_package_initializers_state()) {
        g_package.phase = package_phase::retired;
        return false;
    }
    g_package.phase = package_phase::ready;
    g_package.last_error.clear();
    return true;
}

bool validate_package_contract(uint8_t const * data, size_t size) {
    g_package.last_error.clear();
    if (g_package.phase != package_phase::prepared && g_package.phase != package_phase::ready) {
        g_package.last_error = "IR package set is not prepared";
        return false;
    }
    if (data == nullptr && size != 0) {
        g_package.last_error = "IR package contract pointer is null";
        return false;
    }
    package_binary_reader r(data, size);
    auto matches = [&](bool equal, std::string const & field) {
        if (!r.ok) {
            g_package.last_error = "invalid IR package contract: " + r.error();
            return false;
        }
        if (!equal) {
            g_package.last_error = "IR package manifest/binary contract mismatch: " + field;
            return false;
        }
        return true;
    };

    uint32_t export_count = r.u32();
    if (!matches(export_count == g_package.records.export_summaries.size(), "export count")) {
        return false;
    }
    for (uint32_t i = 0; i < export_count; ++i) {
        export_call_summary_entry const & actual = g_package.records.export_summaries[i];
        std::string field = "export " + std::to_string(i) + " ";
        std::string entry = r.string();
        uint32_t arg_count = r.u32();
        auto effect = r.effect();
        bool boxed = r.boolean();
        if (!matches(entry == name_key(lean::name(actual.name.raw(), true)), field + "entry") ||
            !matches(arg_count == actual.arg_count, field + "argument count") ||
            !matches(effect == actual.effect, field + "effect") ||
            !matches(boxed == actual.needs_boxed_wasm32_boundary, field + "boxed boundary")) {
            return false;
        }
    }

    uint32_t host_count = r.u32();
    if (!matches(host_count == g_package.records.host_imports.size(), "host import count")) {
        return false;
    }
    for (uint32_t i = 0; i < host_count; ++i) {
        host_import_entry const & actual = g_package.records.host_imports[i];
        std::string field = "host import " + std::to_string(i) + " ";
        std::string name = r.string();
        std::string target = r.string();
        uint32_t arity = r.u32();
        uint32_t erased_prefix_args = r.u32();
        auto effect = r.effect();
        if (!matches(name == name_key(lean::name(actual.name.raw(), true)), field + "name") ||
            !matches(target == actual.target, field + "target") ||
            !matches(arity == actual.arity, field + "arity") ||
            !matches(erased_prefix_args == actual.erased_prefix_args, field + "erased prefix arguments") ||
            !matches(effect == actual.effect, field + "effect")) {
            return false;
        }
    }
    if (!r.at_end()) {
        g_package.last_error = "invalid IR package contract: trailing bytes";
        return false;
    }
    return true;
}

std::optional<size_t> host_dispatch_arity(name const & n) {
    if (!n.is_numeral() || !n.is_atomic()) return std::nullopt;
    for (size_t arity = 0; arity < g_package.dispatchers.size(); ++arity) {
        b_lean_obj_arg dispatcher = g_package.dispatchers[arity].raw();
        if (!lean_is_scalar(dispatcher) && lean_name_eq(n.raw(), lean_ctor_get(dispatcher, 0))) {
            return arity;
        }
    }
    return std::nullopt;
}

b_lean_obj_res find_package_decl(b_lean_obj_arg n) {
    if (auto entry = find_indexed_decl(g_package.decl_index.get(), n)) return lookup_ir_decl(entry);
    if (auto arity = host_dispatch_arity(name(n, true))) return g_package.dispatchers[*arity].raw();
    return nullptr;
}

b_lean_obj_res find_package_boxed_decl(b_lean_obj_arg n) {
    return lookup_ir_decl(find_indexed_decl(g_package.boxed_decl_index.get(), n));
}

b_lean_obj_res find_package_init_name(b_lean_obj_arg n) {
    for (init_global_entry const & entry : g_package.records.init_entries) {
        if (lean_name_eq(n, entry.name.raw())) {
            return entry.init_name.raw();
        }
    }
    return nullptr;
}

uint32_t package_call_slot_for_export(uint32_t export_index) {
    if (export_index >= g_package.call_decl_indices.size()) {
        return 0;
    }
    return export_index + 1;
}

object * package_call_slot_name(uint32_t slot) {
    decl_entry const * entry = package_entry_for_call_slot(slot);
    if (entry == nullptr) {
        return nullptr;
    }
    return package_entry_call_name(*entry);
}

bool package_call_summary(uint32_t slot, package_call_runtime_summary & out) {
    export_call_summary_entry const * summary = package_call_summary_entry(slot);
    if (summary == nullptr) {
        return false;
    }
    out.arg_count = summary->arg_count;
    out.effect = summary->effect;
    return true;
}

call_effect host_import_effect(uint32_t slot, size_t value_arity) {
    // The wrapper was constructed from this record. A different arity has no
    // valid return layout and indicates a broken interpreter invariant.
    if (slot >= g_package.records.host_imports.size()) __builtin_trap();
    auto const & host = g_package.records.host_imports[slot];
    auto world = host.effect == call_effect::pure ? 0u : 1u;
    if (host.arity - host.erased_prefix_args - world != value_arity) __builtin_trap();
    return host.effect;
}

uint32_t package_decl_count() {
    return g_package.records.entries.size();
}

bool package_ready() {
    return g_package.phase == package_phase::ready;
}

char const * last_package_error() {
    return g_package.last_error.c_str();
}

uint32_t last_package_error_size() {
    return static_cast<uint32_t>(g_package.last_error.size());
}

char const * package_interface_manifest() {
    return g_package.records.interface_manifest.c_str();
}

uint32_t package_interface_manifest_size() {
    return static_cast<uint32_t>(g_package.records.interface_manifest.size());
}

uint32_t package_format_version() {
    return g_package.records.format_version;
}

} // namespace lean::vir
