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

// Whether the interpreter can resolve a registered native or synthetic dispatch extern.
bool has_native_implementation(lean::name const & declaration);

}
