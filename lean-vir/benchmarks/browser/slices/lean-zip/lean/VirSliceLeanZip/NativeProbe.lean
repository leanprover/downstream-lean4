module

public import Zip.Native.Wide

/-!
Minimal client-native extern probe for `--route vir-fallback`.
Attempting to load a package generated from this module against a generic VIR
Wasm runtime must fail with "extern with no native implementation"; if it
loads, the runtime includes lean-zip's client-native C externs and must be
rejected by `--route vir-fallback`.
-/

public section

namespace VirSliceLeanZip

def probeWideExtern (b : ByteArray) (v : UInt64) : ByteArray :=
  ByteArray.pushUInt64LE b v 0 (Nat.zero_le 8)

end VirSliceLeanZip
