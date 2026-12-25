module

public import Zip.Native.DeflateDynamic

/-!
Thin C-export facade for building the Emscripten (Lean C -> LLVM -> Wasm)
differential baseline directly over unmodified `Zip.Native.Deflate.deflateRaw`.
-/

public section

@[export fir_lean_zip_c_compress_raw]
def firLeanZipCCompressRaw (input : ByteArray) (level : UInt8) : ByteArray :=
  Zip.Native.Deflate.deflateRaw input level
