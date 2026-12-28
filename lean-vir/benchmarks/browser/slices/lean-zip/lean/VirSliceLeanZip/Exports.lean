module

public import Zip.Native.DeflateDynamic
public import Vir

/-!
Thin VIR slice wrapper over the published `v4.37.0` Lean module port of
`lean-zip` (`vir-fallback` route: pure-Lean reference bodies via
`vir_extern_fallback`).
-/

public section

namespace VirSliceLeanZip

vir_extern_fallback ByteArray.pushUInt64LE, ByteArray.ugetUInt32LE,
  ByteArray.ugetUInt64LE, UInt64.ctzFast, ByteArray.usetUInt64LE,
  ByteArray.usetUInt32LE, UInt32.log2Clz

@[vir_export]
def compressRaw (input : ByteArray) (level : UInt8) : ByteArray :=
  Zip.Native.Deflate.deflateRaw input level

end VirSliceLeanZip
