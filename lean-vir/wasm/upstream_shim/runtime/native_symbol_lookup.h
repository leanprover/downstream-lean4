/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#pragma once

namespace lean {
class name;
}

namespace lean::vir {

// Whether the native registry provides an implementation for this package extern.
bool has_native_implementation(lean::name const & declaration);

}
