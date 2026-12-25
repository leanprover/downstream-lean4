#include <stdint.h>

#include <lean/lean.h>

/*
 * Generated Lean C declares Bool arguments as uint8_t while the C++ Lean
 * runtime defines lean_byte_array_copy_slice with bool. Under LLVM LTO these
 * become i8 vs i1; keep the signatures separated via this thin C shim.
 */
extern lean_obj_res lean_byte_array_copy_slice(
    b_lean_obj_arg src,
    lean_obj_arg src_off,
    lean_obj_arg dest,
    lean_obj_arg dest_off,
    lean_obj_arg len,
    bool exact);
extern lean_object *l_ByteArray_empty;

LEAN_EXPORT lean_obj_res fir_lean_byte_array_copy_slice_u8(
    b_lean_obj_arg src,
    lean_obj_arg src_off,
    lean_obj_arg dest,
    lean_obj_arg dest_off,
    lean_obj_arg len,
    uint8_t exact) {
    return lean_byte_array_copy_slice(
        src, src_off, dest, dest_off, len, exact != 0);
}

LEAN_EXPORT lean_obj_res fir_lean_byte_array_extract_u8(
    b_lean_obj_arg src,
    lean_obj_arg begin,
    lean_obj_arg end) {
    lean_obj_res len = lean_nat_sub(end, begin);
    return fir_lean_byte_array_copy_slice_u8(
        src, begin, l_ByteArray_empty, lean_box(0), len, 1);
}
