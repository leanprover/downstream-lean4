/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#pragma once

#include "runtime/call_effect.h"

#include <stddef.h>
#include <stdint.h>

#include <optional>
#include <memory>
#include <string>
#include <vector>

#include "runtime/object_ref.h"

namespace lean::vir {

struct package_ir_storage {
    std::vector<uint8_t> declarations;
    std::vector<object_ref> strings;
    std::vector<object_ref> names;
};

struct decl_entry {
    object_ref name;
    std::optional<object_ref> boxed_base;
    mutable object_ref decl;
    // The interpreter resolves an extern only through the native registry.
    bool is_extern = false;
    package_ir_storage const * storage = nullptr;
    size_t payload_offset = 0;
    size_t payload_size = 0;
};

struct init_global_entry {
    object_ref name;
    object_ref init_name;
};

struct host_import_entry {
    object_ref name;
    std::string target;
    uint32_t arity;
    uint32_t erased_prefix_args;
    call_effect effect;
};

struct export_call_summary_entry {
    object_ref name;
    call_effect effect;
    uint32_t arg_count;
    bool needs_boxed_wasm32_boundary;
};

struct decoded_ir_package {
    std::unique_ptr<package_ir_storage> storage;
    std::vector<decl_entry> entries;
    std::vector<init_global_entry> init_entries;
    std::vector<host_import_entry> host_imports;
    std::vector<export_call_summary_entry> export_summaries;
    std::string interface_manifest;
    uint32_t format_version = 0;

    decoded_ir_package() = default;
    decoded_ir_package(decoded_ir_package const &) = delete;
    decoded_ir_package & operator=(decoded_ir_package const &) = delete;

    void clear();
};

bool decode_ir_package(uint8_t const * data, size_t size, decoded_ir_package & out, std::string & error);
object * materialize_ir_decl(decl_entry const & entry, std::string & error);

}
