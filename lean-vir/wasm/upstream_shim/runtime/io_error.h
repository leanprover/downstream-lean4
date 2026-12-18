/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

#pragma once

#include <string>

#include "runtime/call_effect.h"
#include "runtime/object.h"

namespace lean::vir {

// Report an escaping JS throw while its handle is live, or format the IO error.
// Returns an empty string for an OK result or a missing result.
std::string io_result_error_message(object * result, call_effect effect);

}
