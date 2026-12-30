/*
 * Client-native extern provider shim for `ConLeche.natHash` (`lean_nat_hash`),
 * a `static inline` helper in Lean 4.37's `<lean/lean.h>` (zero custom
 * upstream C files).
 *
 * VIR's client-native extern manifest check verifies that each listed extern
 * symbol is exported by a provider object; this tiny translation unit exports
 * `lean_nat_hash` delegating directly to `<lean/lean.h>`'s own inline helper.
 */
#define lean_nat_hash vir_slice_con_leche_lean_nat_hash_inline
#include <lean/lean.h>
#undef lean_nat_hash

uint64_t lean_nat_hash(b_lean_obj_arg a) {
  return vir_slice_con_leche_lean_nat_hash_inline(a);
}
