/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include "package_decl_provider_types.h"
#include "package_binary_reader.h"
#include "package_ir_builders.h"
#include "package_ir_tags.h"
#include "package_section_directory.h"
#include "vir_interpreter_abi.h"
#include "runtime/utf8.h"

#include <stddef.h>
#include <stdint.h>

#include <string>
#include <vector>

#include "library/ir_types.h"

namespace lean::vir {
namespace {

using ir::type;
using namespace package_ir;
namespace tags = package_ir_tags;

// Keep this FNV-1a-64 definition aligned with the Lean emitter and JS decoder.
uint64_t manifest_checksum(std::string const & value) {
    uint64_t hash = UINT64_C(14695981039346656037);
    for (unsigned char byte : value) {
        hash ^= byte;
        hash *= UINT64_C(1099511628211);
    }
    return hash;
}

class reader : public package_binary_reader {
    package_ir_storage const & m_storage;

public:
    reader(uint8_t const * data, size_t size, package_ir_storage const & storage):
        package_binary_reader(data, size), m_storage(storage) {}

    uint32_t array_count(char const * label, size_t min_item_bytes) {
        uint32_t count = uleb32();
        return count_fits(count, label, min_item_bytes) ? count : 0;
    }

    object_ref const * string_entry() {
        uint32_t index = uleb32();
        if (!ok) return nullptr;
        if (index >= m_storage.strings.size()) {
            fail("string table index out of bounds");
            return nullptr;
        }
        return &m_storage.strings[index];
    }

    object * ir_nat() {
        uint64_t value = uleb<uint64_t>();
        if (!ok) return lean_box(0);
        if (value != 0) return lean_uint64_to_nat(value - 1);

        object_ref const * ref = string_entry();
        if (ref == nullptr) return lean_box(0);
        auto decimal = std::string_view(lean_string_cstr(ref->raw()), lean_string_size(ref->raw()) - 1);
        constexpr std::string_view wide_min = "18446744073709551615";
        if (decimal.size() < wide_min.size() ||
            (decimal.size() == wide_min.size() && decimal < wide_min) ||
            decimal.front() == '0' || decimal.find_first_not_of("0123456789") != std::string_view::npos) {
            fail("invalid large IR natural");
            return lean_box(0);
        }
        return lean_cstr_to_nat(decimal.data());
    }

    object * name() {
        uint32_t index = uleb32();
        if (!ok) return lean_box(0);
        if (index >= m_storage.names.size()) {
            fail("name table index out of bounds");
            return lean_box(0);
        }
        return m_storage.names[index].to_obj_arg();
    }

    type ir_type() {
        uint8_t tag = u8();
        if (!ok) {
            return type::Void;
        }
        switch (static_cast<tags::ir_type_tag>(tag)) {
        case tags::ir_type_tag::Float: return type::Float;
        case tags::ir_type_tag::UInt8: return type::UInt8;
        case tags::ir_type_tag::UInt16: return type::UInt16;
        case tags::ir_type_tag::UInt32: return type::UInt32;
        case tags::ir_type_tag::UInt64: return type::UInt64;
        case tags::ir_type_tag::USize: return type::USize;
        case tags::ir_type_tag::Erased: return type::Irrelevant;
        case tags::ir_type_tag::Object: return type::Object;
        case tags::ir_type_tag::TObject: return type::TObject;
        case tags::ir_type_tag::Float32: return type::Float32;
        case tags::ir_type_tag::Tagged: return type::Tagged;
        case tags::ir_type_tag::Void: return type::Void;
        default:
            fail("unsupported IR type tag " + std::to_string(tag));
            return type::Void;
        }
    }

    object * ir_arg() {
        uint8_t tag = u8();
        if (!ok) {
            return mk_arg_erased();
        }
        switch (static_cast<tags::arg_tag>(tag)) {
        case tags::arg_tag::Var: {
            uint32_t var = variable();
            return mk_arg_var(var);
        }
        case tags::arg_tag::Erased:
            return mk_arg_erased();
        }
        fail("unsupported arg tag " + std::to_string(tag));
        return mk_arg_erased();
    }

    std::vector<object *> ir_args() {
        return object_array("IR argument", 1, [&] { return ir_arg(); });
    }

    object * ir_lit_expr() {
        uint8_t tag = u8();
        if (!ok) {
            return mk_lit_num(static_cast<size_t>(0));
        }
        switch (static_cast<tags::literal_tag>(tag)) {
        case tags::literal_tag::Num:
            return mk_lit_num(ir_nat());
        case tags::literal_tag::String: {
            auto str = string_entry();
            return str == nullptr ? mk_lit_num(static_cast<size_t>(0)) : mk_lit_str(str->to_obj_arg());
        }
        case tags::literal_tag::Float: {
            uint64_t bits = u64();
#if VIR_IR_FLOAT_LITERALS
            return mk_lit_float(bits);
#else
            (void)bits;
            fail("float IR literals require a Lean interpreter with LitVal.float support");
            return mk_lit_num(static_cast<size_t>(0));
#endif
        }
        case tags::literal_tag::Float32: {
            uint32_t bits = u32();
#if VIR_IR_FLOAT_LITERALS
            return mk_lit_float32(bits);
#else
            (void)bits;
            fail("float32 IR literals require a Lean interpreter with LitVal.float32 support");
            return mk_lit_num(static_cast<size_t>(0));
#endif
        }
        }
        fail("unsupported literal tag " + std::to_string(tag));
        return mk_lit_num(static_cast<size_t>(0));
    }

    object * ir_ctor_info() {
        object * n = name();
        uint32_t cidx = uleb32();
        uint32_t size = uleb32();
        uint32_t usize = uleb32();
        uint32_t ssize = uleb32();
        return mk_ctor_info(n, cidx, size, usize, ssize);
    }

    object * ir_expr() {
        uint8_t tag = u8();
        if (!ok) {
            return mk_lit_num(static_cast<size_t>(0));
        }
        switch (static_cast<tags::expr_tag>(tag)) {
        case tags::expr_tag::Ctor: {
            object * info = ir_ctor_info();
            object * ctor_args = mk_array(ir_args());
            return mk_ctor_expr(info, ctor_args);
        }
        case tags::expr_tag::Reset: {
            uint32_t n = uleb32();
            uint32_t var = variable();
            return mk_reset(n, var);
        }
        case tags::expr_tag::Reuse: {
            uint32_t var = variable();
            object * info = ir_ctor_info();
            bool update_header = boolean();
            object * ctor_args = mk_array(ir_args());
            return mk_reuse(var, info, update_header, ctor_args);
        }
        case tags::expr_tag::Proj: {
            uint32_t idx = uleb32();
            uint32_t var = variable();
            return mk_proj(idx, var);
        }
        case tags::expr_tag::UProj: {
            uint32_t idx = uleb32();
            uint32_t var = variable();
            return mk_uproj(idx, var);
        }
        case tags::expr_tag::SProj: {
            uint32_t idx = uleb32();
            uint32_t offset = uleb32();
            uint32_t var = variable();
            return mk_sproj(idx, offset, var);
        }
        case tags::expr_tag::Fap: {
            object * fn = name();
            object * fn_args = mk_array(ir_args());
            return mk_fap(fn, fn_args);
        }
        case tags::expr_tag::Pap: {
            object * fn = name();
            object * fn_args = mk_array(ir_args());
            return mk_pap(fn, fn_args);
        }
        case tags::expr_tag::Ap: {
            uint32_t var = variable();
            object * fn_args = mk_array(ir_args());
            return mk_ap(var, fn_args);
        }
        case tags::expr_tag::Box: {
            type t = ir_type();
            uint32_t var = variable();
            return mk_box(t, var);
        }
        case tags::expr_tag::Unbox: {
            uint32_t var = variable();
            return mk_unbox(var);
        }
        case tags::expr_tag::Lit:
            return ir_lit_expr();
        case tags::expr_tag::IsShared: {
            uint32_t var = variable();
            return mk_is_shared(var);
        }
        default:
            fail("unsupported expression tag " + std::to_string(tag));
            return mk_lit_num(static_cast<size_t>(0));
        }
    }

    object * ir_param() {
        uint32_t var = variable();
        bool borrow = boolean();
        type t = ir_type();
        return mk_param(var, t, borrow);
    }

    std::vector<object *> ir_params() {
        return object_array("IR parameter", 3, [&] { return ir_param(); });
    }

    object * ir_alt() {
        uint8_t tag = u8();
        if (!ok) {
            return mk_default_alt(mk_unreachable());
        }
        switch (static_cast<tags::alt_tag>(tag)) {
        case tags::alt_tag::Ctor: {
            object * info = ir_ctor_info();
            object * alt_body = ir_body();
            return mk_ctor_alt(info, alt_body);
        }
        case tags::alt_tag::Default: {
            object * alt_body = ir_body();
            return mk_default_alt(alt_body);
        }
        }
        fail("unsupported alternative tag " + std::to_string(tag));
        return mk_default_alt(mk_unreachable());
    }

    std::vector<object *> ir_alts() {
        return object_array("IR alternative", 2, [&] { return ir_alt(); });
    }

    object * ir_body() {
        uint8_t tag = u8();
        if (!ok) {
            return mk_unreachable();
        }
        switch (static_cast<tags::body_tag>(tag)) {
        case tags::body_tag::VDecl: {
            uint32_t var = variable();
            type t = ir_type();
            object * value = ir_expr();
            object * cont = ir_body();
            return mk_vdecl(var, t, value, cont);
        }
        case tags::body_tag::JDecl: {
            uint32_t jp = join_point();
            object * ps = mk_array(ir_params());
            object * value = ir_body();
            object * cont = ir_body();
            return mk_jdecl(jp, ps, value, cont);
        }
        case tags::body_tag::Set: {
            uint32_t var = variable();
            uint32_t idx = uleb32();
            object * value = ir_arg();
            object * cont = ir_body();
            return mk_set(var, idx, value, cont);
        }
        case tags::body_tag::SetTag: {
            uint32_t var = variable();
            uint32_t cidx = uleb32();
            object * cont = ir_body();
            return mk_set_tag(var, cidx, cont);
        }
        case tags::body_tag::USet: {
            uint32_t target = variable();
            uint32_t idx = uleb32();
            uint32_t source = variable();
            object * cont = ir_body();
            return mk_uset(target, idx, source, cont);
        }
        case tags::body_tag::SSet: {
            uint32_t target = variable();
            uint32_t idx = uleb32();
            uint32_t offset = uleb32();
            uint32_t source = variable();
            type t = ir_type();
            object * cont = ir_body();
            return mk_sset(target, idx, offset, source, t, cont);
        }
        case tags::body_tag::Inc: {
            uint32_t var = variable();
            uint32_t amount = uleb32();
            bool maybe_scalar = boolean();
            bool persistent = boolean();
            object * cont = ir_body();
            return mk_inc(var, amount, maybe_scalar, persistent, cont);
        }
        case tags::body_tag::Dec: {
            uint32_t var = variable();
            uint32_t amount = uleb32();
            bool maybe_scalar = boolean();
            bool persistent = boolean();
            object * cont = ir_body();
            return mk_dec(var, amount, maybe_scalar, persistent, cont);
        }
        case tags::body_tag::Del: {
            uint32_t var = variable();
            object * cont = ir_body();
            return mk_del(var, cont);
        }
        case tags::body_tag::Case: {
            object * tid = name();
            uint32_t var = variable();
            type t = ir_type();
            object * case_alts = mk_array(ir_alts());
            return mk_case(tid, var, t, case_alts);
        }
        case tags::body_tag::Ret: {
            object * value = ir_arg();
            return mk_ret(value);
        }
        case tags::body_tag::Jmp: {
            uint32_t jp = join_point();
            object * jmp_args = mk_array(ir_args());
            return mk_jmp(jp, jmp_args);
        }
        case tags::body_tag::Unreachable:
            return mk_unreachable();
        default:
            fail("unsupported function body tag " + std::to_string(tag));
            return mk_unreachable();
        }
    }

    object * ir_decl(object * fn, bool is_extern) {
        object * ps = mk_array(ir_params());
        type result_type = ir_type();
        if (is_extern) return mk_extern_decl(fn, ps, result_type);
        object * body = ir_body();
        return mk_fun_decl(fn, ps, result_type, body, max_jp, max_var);
    }

    host_import_entry host_import() {
        object_ref n(name());
        auto str = string_entry();
        std::string target;
        if (str != nullptr) {
            target.assign(lean_string_cstr(str->raw()), lean_string_size(str->raw()) - 1);
        }
        uint32_t arity = uleb32();
        uint32_t erased_prefix_args = uleb32();
        auto layout = effect();
        return { std::move(n), std::move(target), arity, erased_prefix_args, layout };
    }

    export_call_summary_entry export_summary() {
        object_ref n(name());
        auto layout = effect();
        uint32_t arg_count = uleb32();
        bool needs_boxed_wasm32_boundary = boolean();
        return { std::move(n), layout, arg_count, needs_boxed_wasm32_boundary };
    }

private:
    uint32_t max_var = 0;
    uint32_t max_jp = 0;

    // IR identifiers are one-based stack indices. Track every occurrence,
    // including join-point parameters and references in alternative bodies.
    uint32_t frame_index(uint32_t & maximum) {
        uint32_t index = uleb32();
        if (ok && index == 0) fail("IR frame index must be positive");
        if (index > maximum) maximum = index;
        return index;
    }

    uint32_t variable() { return frame_index(max_var); }
    uint32_t join_point() { return frame_index(max_jp); }

    template <typename F>
    std::vector<object *> object_array(char const * label, size_t min_item_bytes, F read_one) {
        uint32_t count = array_count(label, min_item_bytes);
        std::vector<object *> out;
        out.reserve(count);
        for (uint32_t i = 0; i < count && ok; i++) {
            out.push_back(read_one());
        }
        return out;
    }
};

static void read_strings(reader & r, package_ir_storage & storage) {
    uint32_t count = r.array_count("string table entry", 1);
    auto & strings = storage.strings;
    strings.reserve(count);
    for (uint32_t i = 0; i < count && r.ok; i++) {
        auto bytes = r.take(r.uleb32());
        if (!r.ok) return;
        size_t pos = 0, chars = 0;
        if (!validate_utf8(reinterpret_cast<uint8_t const *>(bytes.data()), bytes.size(), pos, chars)) {
            r.fail("invalid UTF-8 string table entry");
            return;
        }
        strings.emplace_back(lean_mk_string_unchecked(bytes.data(), bytes.size(), chars));
    }
}

static void read_names(reader & r, package_ir_storage & storage) {
    uint32_t count = r.array_count("name table entry", 3);
    auto & names = storage.names;
    names.reserve(static_cast<size_t>(count) + 1);
    static_assert(static_cast<uint8_t>(tags::name_tag::Anonymous) == 0);
    names.emplace_back(); // Name.anonymous
    for (uint32_t i = 0; i < count && r.ok; i++) {
        auto tag = static_cast<tags::name_tag>(r.u8());
        if (tag != tags::name_tag::String && tag != tags::name_tag::Numeral) {
            r.fail("unsupported name table node tag");
            break;
        }
        object_ref prefix(r.name());
        if (tag == tags::name_tag::String) {
            auto part = r.string_entry();
            if (r.ok) names.emplace_back(mk_name_str(prefix.steal(), part->to_obj_arg()));
        } else {
            object_ref value(r.ir_nat());
            if (r.ok) names.emplace_back(mk_name_num(prefix.steal(), value.steal()));
        }
    }
}

static std::vector<decl_entry> read_ir_decl_entries(reader & r, uint32_t count, package_ir_storage const & storage) {
    std::vector<decl_entry> entries;
    if (!r.count_fits(count, "declaration", 6)) return entries;
    entries.reserve(count);
    for (uint32_t i = 0; i < count && r.ok; i++) {
        decl_entry entry;
        entry.name = object_ref(r.name());
        if (r.boolean()) entry.boxed_base.emplace(r.name());
        auto tag = static_cast<tags::decl_tag>(r.u8());
        entry.is_extern = tag == tags::decl_tag::Extern;
        if (tag != tags::decl_tag::Fun && !entry.is_extern) {
            r.fail("unsupported declaration tag");
            break;
        }
        size_t length = r.uleb32();
        if (length < (entry.is_extern ? 2 : 3)) {
            r.fail("declaration payload too short");
            break;
        }
        entry.storage = &storage;
        entry.payload_offset = r.pos();
        entry.payload_size = length;
        r.take(length);
        if (!r.ok) break;
        if (entry.is_extern) {
            std::string error;
            if (materialize_ir_decl(entry, error) == nullptr) {
                r.fail(error);
                break;
            }
        }
        entries.push_back(std::move(entry));
    }
    return entries;
}

static std::vector<init_global_entry> read_init_entries(reader & r) {
    uint32_t count = r.array_count("initializer entry", 2);
    std::vector<init_global_entry> entries;
    entries.reserve(count);
    for (uint32_t i = 0; i < count && r.ok; i++) {
        object_ref n(r.name());
        object_ref init_name(r.name());
        entries.push_back({ std::move(n), std::move(init_name) });
    }
    return entries;
}

static std::vector<host_import_entry> read_host_imports(reader & r) {
    uint32_t count = r.array_count("host import entry", 5);
    std::vector<host_import_entry> entries;
    entries.reserve(count);
    for (uint32_t i = 0; i < count && r.ok; i++) {
        entries.push_back(r.host_import());
    }
    return entries;
}

static std::vector<export_call_summary_entry> read_export_summaries(reader & r) {
    uint32_t count = r.array_count("export summary entry", 4);
    std::vector<export_call_summary_entry> entries;
    entries.reserve(count);
    for (uint32_t i = 0; i < count && r.ok; i++) {
        entries.push_back(r.export_summary());
    }
    return entries;
}

static bool finish_section(package_binary_reader const & r, char const * label, std::string & error) {
    if (!r.ok) {
        error = std::string("invalid IR package section `") + label + "`: " + r.error();
        return false;
    }
    if (!r.at_end()) {
        error = std::string("trailing bytes in IR package section `") + label + "` at byte " + std::to_string(r.pos());
        return false;
    }
    return true;
}

} // namespace

void decoded_ir_package::clear() {
    entries.clear();
    storage.reset();
    init_entries.clear();
    host_imports.clear();
    export_summaries.clear();
    interface_manifest.clear();
    format_version = 0;
}

object * materialize_ir_decl(decl_entry const & entry, std::string & error) {
    if (!lean_is_scalar(entry.decl.raw())) return entry.decl.raw();
    auto const & storage = *entry.storage;
    reader r(storage.declarations.data() + entry.payload_offset, entry.payload_size, storage);
    object_ref decoded(r.ir_decl(entry.name.to_obj_arg(), entry.is_extern));
    if (!finish_section(r, "declaration payload", error)) return nullptr;
    entry.decl = std::move(decoded);
    return entry.decl.raw();
}

bool decode_ir_package(uint8_t const * data, size_t size, decoded_ir_package & out, std::string & error) {
    error.clear();
    out.clear();
    if (data == nullptr && size != 0) {
        error = "IR package pointer is null";
        return false;
    }

    package_binary_reader r(data, size);
    std::string magic = r.string();
    uint32_t version = r.u32();
    uint32_t count = r.u32();
    if (!r.ok) {
        error = r.error();
        return false;
    }
    if (magic != "lean-vir-ir-package") {
        error = "invalid IR package magic `" + magic + "`";
        return false;
    }
    if (version != supported_package_format_version) {
        error = "unsupported IR package version " + std::to_string(version) +
            " (expected " + std::to_string(supported_package_format_version) + ")";
        return false;
    }

    package_section_directory directory;
    if (!read_package_section_directory(r, size, directory, error)) {
        return false;
    }

    out.storage = std::make_unique<package_ir_storage>();
    auto & storage = *out.storage;
    reader strings_reader(data + directory.strings.offset, directory.strings.byte_length, storage);
    read_strings(strings_reader, storage);
    if (!finish_section(strings_reader, package_section_label(package_section_strings), error)) {
        return false;
    }
    reader names_reader(data + directory.names.offset, directory.names.byte_length, storage);
    read_names(names_reader, storage);
    if (!finish_section(names_reader, package_section_label(package_section_names), error)) {
        return false;
    }

    auto decl_start = data + directory.declarations.offset;
    storage.declarations.assign(decl_start, decl_start + directory.declarations.byte_length);
    reader decls_reader(storage.declarations.data(), storage.declarations.size(), storage);
    out.entries = read_ir_decl_entries(decls_reader, count, storage);
    if (!finish_section(decls_reader, package_section_label(package_section_declarations), error)) {
        return false;
    }

    reader init_reader(data + directory.init_globals.offset, directory.init_globals.byte_length, storage);
    out.init_entries = read_init_entries(init_reader);
    if (!finish_section(init_reader, package_section_label(package_section_init_globals), error)) {
        return false;
    }

    reader host_import_reader(data + directory.host_imports.offset, directory.host_imports.byte_length, storage);
    out.host_imports = read_host_imports(host_import_reader);
    if (!finish_section(host_import_reader, package_section_label(package_section_host_imports), error)) {
        return false;
    }

    reader export_summary_reader(data + directory.export_summaries.offset, directory.export_summaries.byte_length, storage);
    out.export_summaries = read_export_summaries(export_summary_reader);
    if (!finish_section(export_summary_reader, package_section_label(package_section_export_summaries), error)) {
        return false;
    }

    package_binary_reader manifest_reader(data + directory.interface_manifest.offset, directory.interface_manifest.byte_length);
    uint64_t expected_manifest_checksum = manifest_reader.u32();
    expected_manifest_checksum |= static_cast<uint64_t>(manifest_reader.u32()) << 32;
    out.interface_manifest = manifest_reader.string();
    if (!finish_section(manifest_reader, package_section_label(package_section_interface_manifest), error)) {
        return false;
    }
    if (out.interface_manifest.empty()) {
        error = "IR package is missing an embedded interface manifest";
        return false;
    }
    if (manifest_checksum(out.interface_manifest) != expected_manifest_checksum) {
        error = "IR package interface manifest checksum mismatch";
        return false;
    }

    out.format_version = version;
    return true;
}

} // namespace lean::vir
