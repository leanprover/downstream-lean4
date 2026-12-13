/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#pragma once

#include "runtime/object.h"
#include "vir_interpreter_abi.h"

namespace lean::vir {

// A hook either receives a reference to consume or borrows the caller's.
// C++ name and environment wrappers always take an owned reference.
inline void release_lookup_arg(object * value) {
    if constexpr (!VIR_IR_BORROWS_LOOKUPS) lean_dec(value);
}

inline object * own_lookup_arg(object * value) {
    if constexpr (VIR_IR_BORROWS_LOOKUPS) lean_inc(value);
    return value;
}

}
