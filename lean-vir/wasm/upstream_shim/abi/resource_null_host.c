/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

extern _Noreturn void lean_internal_panic(char const * message);

/* Lake links the boxed binding on the host. A live JsHandle requires Wasm. */
unsigned char vir_resource_is_null(void const * handle) {
    (void)handle;
    lean_internal_panic("vir_resource_is_null requires the VIR Wasm runtime");
}

/* Host executables can link RuntimeM.run but cannot create a live JS handle. */
void * vir_runtime_rethrow(void const * handle) {
    (void)handle;
    lean_internal_panic("vir_runtime_rethrow requires the VIR Wasm runtime");
}
