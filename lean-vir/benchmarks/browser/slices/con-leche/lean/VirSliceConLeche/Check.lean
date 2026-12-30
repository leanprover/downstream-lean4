module

public import ConLeche.Frontend.ExportC
public import ConLeche.Frontend.Prelude
public import ConLeche.Cached.Decls

/-!
Pure NDJSON checking entry point over unmodified upstream `leanprover/con-leche`.

Returns a compact verdict code matching FIR's `FirSliceConLeche.checkNdjsonCode`:
- `0`: ok (verified)
- `1`: invalid
- `2`: notImplemented (declined, e.g. sorry / non-standard axiom / unsupported feature)
- `3`: internal error
-/

@[expose] public section

namespace VirSliceConLeche

def checkNdjsonCode (bytes : ByteArray) : UInt32 :=
  match ConLeche.Frontend.builtinPreludeE with
  | .error _ => 3
  | .ok pre =>
      match ConLeche.Frontend.parseChunks [bytes] with
      | .error (err, _) =>
          match err with
          | .invalid _ => 1
          | .notImplemented _ => 2
          | .internal _ => 3
      | .ok parsed =>
          let decls := ConLeche.Frontend.preparePrelude pre parsed.decls
          match ConLeche.Cached.checkDecls .verified [] 1000000 decls with
          | .ok _ => 0
          | .error (err, _) =>
              match err with
              | .invalid _ => 1
              | .notImplemented _ => 2
              | .internal _ => 3

def verdictLabel (code : UInt32) : String :=
  match code with
  | 0 => "ok"
  | 1 => "invalid"
  | 2 => "notImplemented"
  | 3 => "internal"
  | _ => "unknown"

def canonicalVerdictJson (code : UInt32) : String :=
  s!"\{\"verdict\":{code.toNat},\"label\":\"{verdictLabel code}\"}\n"

end VirSliceConLeche
