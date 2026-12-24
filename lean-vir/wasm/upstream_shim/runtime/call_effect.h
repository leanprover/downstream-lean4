/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

#pragma once

#include <stdint.h>

namespace lean::vir {

// Shared by package summaries, the manifest contract and the closure ABI.
// Both effectful calls consume a world argument but their errors differ.
// `io` is Lean's own IO. Only module initializers use it.
enum class call_effect : uint8_t { pure = 0, io = 1, runtime = 2 };

// Effects that a package interface or a closure call may declare.
constexpr bool valid_call_effect(uint32_t tag) {
    return tag == static_cast<uint32_t>(call_effect::pure) ||
        tag == static_cast<uint32_t>(call_effect::runtime);
}

// Constructor indices in Lean.Vir.Error, each with one owned field:
// `lean` holds the message String and `js` the rooted JavaScript handle.
enum class runtime_failure : unsigned { lean = 0, js = 1 };

}
