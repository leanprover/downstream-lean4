module

public import Zip.Native.DeflateDynamic
public import Vir

/-!
Thin VIR slice wrapper for the `vir-client-native` route over the published
`v4.37.0` Lean module port of `lean-zip`.

Unlike `Exports.lean` (`vir-fallback`), this entry does NOT declare
`vir_extern_fallback`; instead it pairs with a client-native Wasm runtime built
with `VIR_NATIVE_EXTERN_MANIFEST` compiling upstream `c/bytearray_wide_ffi.c`
directly into Wasm.
-/

public section

namespace VirSliceLeanZip

@[vir_export]
def compressRawNative (input : ByteArray) (level : UInt8) : ByteArray :=
  Zip.Native.Deflate.deflateRaw input level

end VirSliceLeanZip
