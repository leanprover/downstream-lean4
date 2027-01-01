/*
Copyright (c) 2027 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#pragma once

#include <lean/lean.h>
#include "vir_interpreter_abi.h"

// Only the generated boxed wrappers and io_stubs.cpp include this header.
// Read lean.h first so its inline definitions stay intact. With NDEBUG the
// inline operations omit their slot checks. Route VIR's calls and definitions
// to the corresponding out-of-line ABI, even for ordinary single-threaded refs.
#if VIR_RUNTIME_INLINE_ST_REF
#define lean_st_ref_get lean_st_ref_get_mt
#define lean_st_ref_get_field lean_st_ref_get_field_mt
#define lean_st_ref_swap lean_st_ref_swap_mt
#define lean_st_ref_put lean_st_ref_put_mt
#define lean_st_ref_take lean_st_ref_take_mt
#endif
