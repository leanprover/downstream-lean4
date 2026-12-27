/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include "package_binary_reader.h"
#include "package_decl_provider_types.h"
#include "package_ir_tags.h"
#include "package_section_directory.h"
#include "vir_interpreter_abi.h"

#include <stdio.h>
#include <utility>

namespace {

namespace tags = lean::vir::package_ir_tags;

// Encode a small package fixture independently of the native IR builders.
struct encoder {
    std::vector<uint8_t> data;

    void u8(uint8_t value) { data.push_back(value); }
    template <typename T> void tag(T value) { u8(static_cast<uint8_t>(value)); }
    void u32(uint32_t value) {
        for (unsigned shift = 0; shift < 32; shift += 8) u8(value >> shift);
    }
    void u64(uint64_t value) {
        u32(static_cast<uint32_t>(value));
        u32(static_cast<uint32_t>(value >> 32));
    }
    void string(std::string const & value) {
        u32(value.size());
        data.insert(data.end(), value.begin(), value.end());
    }
    void append(std::vector<uint8_t> const & bytes) {
        data.insert(data.end(), bytes.begin(), bytes.end());
    }
    void uleb(uint32_t value) {
        while (value >= 128) {
            u8((value & 127) | 128);
            value >>= 7;
        }
        u8(value);
    }
    void param(uint32_t id) {
        uleb(id);
        u8(0); // not borrowed
        tag(tags::ir_type_tag::Object);
    }
    void function(uint32_t name, encoder const & body, bool has_param = true) {
        encoder payload;
        payload.uleb(has_param ? 1 : 0);
        if (has_param) payload.param(1);
        payload.tag(tags::ir_type_tag::Object);
        payload.append(body.data);
        uleb(name);
        u8(0); // no boxed base
        tag(tags::decl_tag::Fun);
        uleb(payload.data.size());
        append(payload.data);
    }
    void variable(uint32_t id) { tag(tags::arg_tag::Var); uleb(id); }
    void ret(uint32_t id) { tag(tags::body_tag::Ret); variable(id); }
    void jump(uint32_t id, bool has_arg) {
        tag(tags::body_tag::Jmp);
        uleb(id);
        uleb(has_arg ? 1 : 0);
        if (has_arg) variable(1);
    }
};

std::vector<uint8_t> frame_fixture() {
    using namespace lean::vir;
    encoder decls, nested;
    // j3 () := case x1 of default => j7 (x19) := return x1; jump j7 x1
    //          jump j3
    // x19 is unused: the maximum must come from the nested parameter itself.
    nested.tag(tags::body_tag::JDecl); nested.uleb(3); nested.uleb(0);
    nested.tag(tags::body_tag::Case); nested.uleb(2); nested.uleb(1);
    nested.tag(tags::ir_type_tag::Object); nested.uleb(1);
    nested.tag(tags::alt_tag::Default);
    nested.tag(tags::body_tag::JDecl); nested.uleb(7); nested.uleb(1); nested.param(19);
    nested.ret(1);
    nested.jump(7, true);
    nested.jump(3, false);
    decls.function(1, nested);

    // A smaller nonzero frame must not inherit either maximum from nested.
    encoder smaller;
    smaller.tag(tags::body_tag::JDecl); smaller.uleb(2); smaller.uleb(1); smaller.param(3);
    smaller.ret(3);
    smaller.jump(2, true);
    decls.function(3, smaller);

    encoder no_joins, empty;
    no_joins.ret(1);
    empty.tag(tags::body_tag::Ret); empty.tag(tags::arg_tag::Erased);
    decls.function(4, no_joins);
    decls.function(5, empty, false);

    encoder strings, names, empty_table;
    std::vector<std::string> components = {"nested", "Object", "smaller", "noJoins", "empty"};
    strings.uleb(components.size());
    names.uleb(components.size());
    for (uint32_t i = 0; i < components.size(); ++i) {
        std::string const & component = components[i];
        strings.uleb(component.size());
        strings.data.insert(strings.data.end(), component.begin(), component.end());
        names.tag(tags::name_tag::String); names.uleb(0); names.uleb(i);
    }
    empty_table.uleb(0);
    // The decoder only checks manifest presence/checksum, not its JSON schema.
    std::string manifest = "{}";
    uint64_t checksum = UINT64_C(14695981039346656037);
    for (unsigned char byte : manifest) {
        checksum = (checksum ^ byte) * UINT64_C(1099511628211);
    }
    encoder manifest_section;
    manifest_section.u32(static_cast<uint32_t>(checksum));
    manifest_section.u32(static_cast<uint32_t>(checksum >> 32));
    manifest_section.string(manifest);
    std::vector<std::pair<uint32_t, encoder>> sections = {
        {package_section_declarations, decls},
        {package_section_init_globals, empty_table},
        {package_section_host_imports, empty_table},
        {package_section_export_summaries, empty_table},
        {package_section_interface_manifest, manifest_section},
        {package_section_strings, strings},
        {package_section_names, names},
    };
    encoder package;
    package.string("lean-vir-ir-package");
    package.u32(supported_package_format_version);
    package.u32(4);
    package.u32(sections.size());
    uint32_t offset = package.data.size() + sections.size() * 12;
    for (auto const & [kind, section] : sections) {
        package.u32(kind);
        package.u32(offset);
        package.u32(section.data.size());
        offset += section.data.size();
    }
    for (auto const & [kind, section] : sections) {
        package.data.insert(package.data.end(), section.data.begin(), section.data.end());
    }
    return package.data;
}

std::vector<uint8_t> float_literal_fixture(uint64_t f64_bits, uint32_t f32_bits) {
    using namespace lean::vir;
    encoder decls, f64_body, f32_body;
    f64_body.tag(tags::body_tag::VDecl); f64_body.uleb(1); f64_body.tag(tags::ir_type_tag::Float);
    f64_body.tag(tags::expr_tag::Lit); f64_body.tag(tags::literal_tag::Float); f64_body.u64(f64_bits);
    f64_body.ret(1);
    decls.function(1, f64_body, false);

    f32_body.tag(tags::body_tag::VDecl); f32_body.uleb(1); f32_body.tag(tags::ir_type_tag::Float32);
    f32_body.tag(tags::expr_tag::Lit); f32_body.tag(tags::literal_tag::Float32); f32_body.u32(f32_bits);
    f32_body.ret(1);
    decls.function(2, f32_body, false);

    encoder strings, names, empty_table;
    std::vector<std::string> components = {"f64Const", "f32Const"};
    strings.uleb(components.size());
    names.uleb(components.size());
    for (uint32_t i = 0; i < components.size(); ++i) {
        std::string const & component = components[i];
        strings.uleb(component.size());
        strings.data.insert(strings.data.end(), component.begin(), component.end());
        names.tag(tags::name_tag::String); names.uleb(0); names.uleb(i);
    }
    empty_table.uleb(0);
    std::string manifest = "{}";
    uint64_t checksum = UINT64_C(14695981039346656037);
    for (unsigned char byte : manifest) {
        checksum = (checksum ^ byte) * UINT64_C(1099511628211);
    }
    encoder manifest_section;
    manifest_section.u64(checksum);
    manifest_section.string(manifest);
    std::vector<std::pair<uint32_t, encoder>> sections = {
        {package_section_declarations, decls},
        {package_section_init_globals, empty_table},
        {package_section_host_imports, empty_table},
        {package_section_export_summaries, empty_table},
        {package_section_interface_manifest, manifest_section},
        {package_section_strings, strings},
        {package_section_names, names},
    };
    encoder package;
    package.string("lean-vir-ir-package");
    package.u32(supported_package_format_version);
    package.u32(2);
    package.u32(sections.size());
    uint32_t offset = package.data.size() + sections.size() * 12;
    for (auto const & [kind, section] : sections) {
        package.u32(kind);
        package.u32(offset);
        package.u32(section.data.size());
        offset += section.data.size();
    }
    for (auto const & [kind, section] : sections) {
        package.data.insert(package.data.end(), section.data.begin(), section.data.end());
    }
    return package.data;
}

} // namespace

int main() {
    auto bytes = frame_fixture();
    lean::vir::decoded_ir_package package;
    std::string error;
    if (!lean::vir::decode_ir_package(bytes.data(), bytes.size(), package, error)) {
        fprintf(stderr, "frame fixture failed to decode: %s\n", error.c_str());
        return 1;
    }
    if (package.entries.size() != 4) {
        fprintf(stderr, "expected four decoded declarations, got %zu\n", package.entries.size());
        return 1;
    }
    // The original upload can be freed or overwritten before any lookups.
    bytes.assign(bytes.size(), 0xff);
    size_t const expected[][2] = {{7, 19}, {2, 3}, {0, 1}, {0, 0}};
    for (size_t i = 0; i < package.entries.size(); ++i) {
        auto const & entry = package.entries[i];
        if (!lean_is_scalar(entry.decl.raw())) {
            fprintf(stderr, "declaration %zu was decoded eagerly\n", i);
            return 1;
        }
        lean::object * decl = lean::vir::materialize_ir_decl(entry, error);
        if (decl == nullptr || lean::vir::materialize_ir_decl(entry, error) != decl) {
            fprintf(stderr, "declaration %zu decode/cache failure: %s\n", i, error.c_str());
            return 1;
        }
        lean::object * info = lean_ctor_get(decl, 4);
        size_t max_jp = lean_unbox(lean_ctor_get(info, 1));
        size_t max_var = lean_unbox(lean_ctor_get(info, 2));
        if (max_jp != expected[i][0] || max_var != expected[i][1]) {
            fprintf(stderr, "declaration %zu: expected frame (%zu, %zu), got (%zu, %zu)\n",
                i, expected[i][0], expected[i][1], max_jp, max_var);
            return 1;
        }
    }
    uint64_t const expected_f64 = UINT64_C(0x3ff3be76c8b43958);
    uint32_t const expected_f32 = UINT32_C(0xbf800000);
    auto float_bytes = float_literal_fixture(expected_f64, expected_f32);
    lean::vir::decoded_ir_package float_pkg;
    if (!lean::vir::decode_ir_package(float_bytes.data(), float_bytes.size(), float_pkg, error)) {
        fprintf(stderr, "float literal fixture failed to decode package envelope: %s\n", error.c_str());
        return 1;
    }
    if (float_pkg.entries.size() != 2) {
        fprintf(stderr, "expected two float literal declarations, got %zu\n", float_pkg.entries.size());
        return 1;
    }
#if VIR_IR_FLOAT_LITERALS
    lean::object * f64_decl = lean::vir::materialize_ir_decl(float_pkg.entries[0], error);
    if (f64_decl == nullptr) {
        fprintf(stderr, "f64 literal declaration failed to decode: %s\n", error.c_str());
        return 1;
    }
    lean::object * f64_vdecl = lean_ctor_get(f64_decl, 3);
    lean::object * f64_expr = lean_ctor_get(f64_vdecl, 2);
    lean::object * f64_lit = lean_ctor_get(f64_expr, 0);
    if (lean_obj_tag(f64_expr) != 11 || lean_obj_tag(f64_lit) != 3 ||
        lean_ctor_num_objs(f64_lit) != 0 || lean_ctor_get_uint64(f64_lit, 0) != expected_f64) {
        fputs("decoded Float literal did not match expected LitVal.float layout/bits\n", stderr);
        return 1;
    }

    lean::object * f32_decl = lean::vir::materialize_ir_decl(float_pkg.entries[1], error);
    if (f32_decl == nullptr) {
        fprintf(stderr, "f32 literal declaration failed to decode: %s\n", error.c_str());
        return 1;
    }
    lean::object * f32_vdecl = lean_ctor_get(f32_decl, 3);
    lean::object * f32_expr = lean_ctor_get(f32_vdecl, 2);
    lean::object * f32_lit = lean_ctor_get(f32_expr, 0);
    if (lean_obj_tag(f32_expr) != 11 || lean_obj_tag(f32_lit) != 4 ||
        lean_ctor_num_objs(f32_lit) != 0 || lean_ctor_get_uint32(f32_lit, 0) != expected_f32) {
        fputs("decoded Float32 literal did not match expected LitVal.float32 layout/bits\n", stderr);
        return 1;
    }
#else
    if (lean::vir::materialize_ir_decl(float_pkg.entries[0], error) != nullptr ||
        error.find("LitVal.float") == std::string::npos) {
        fprintf(stderr, "expected Float literal decode rejection without VIR_IR_FLOAT_LITERALS, got: %s\n", error.c_str());
        return 1;
    }
    if (lean::vir::materialize_ir_decl(float_pkg.entries[1], error) != nullptr ||
        error.find("LitVal.float32") == std::string::npos) {
        fprintf(stderr, "expected Float32 literal decode rejection without VIR_IR_FLOAT_LITERALS, got: %s\n", error.c_str());
        return 1;
    }
#endif
    puts("package IR decoder nested parameters, float literals, and per-declaration frame bounds ok");
    return 0;
}
