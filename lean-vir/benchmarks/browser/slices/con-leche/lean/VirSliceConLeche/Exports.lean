module

public import VirSliceConLeche.Check
public import Vir

/-!
Thin VIR slice export for the `vir-client-native` route over unmodified upstream
`leanprover/con-leche`.

Paired with a client-native Wasm runtime built with `VIR_NATIVE_EXTERN_MANIFEST`
registering `ConLeche.natHash` (`lean_nat_hash` from `<lean/lean.h>`).
-/

public section

namespace VirSliceConLeche

@[vir_export]
def checkNdjsonCodeExport (bytes : ByteArray) : UInt32 :=
  checkNdjsonCode bytes

end VirSliceConLeche
