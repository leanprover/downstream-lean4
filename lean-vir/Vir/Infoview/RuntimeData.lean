/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

meta import Lean.Elab.BuiltinNotation
meta import Vir.Infoview.Assets
meta import Vir.Resources.Embed
meta import Vir.Resources.Members

namespace Lean.Vir.Infoview.Internal

/-- Content ID, descriptor JSON and Base64 Wasm for the runtime RPC. Keep
the large literal separate from the handler so edits do not re-encode it. -/
public meta def runtimeFields : String × String × String := by_elab
  let bundle ← _root_.Vir.Resources.readSourcePack "../../.vir-generated/VirResourceRuntime.virres"
  let payload ← match bundle.runtimePayload with
    | .ok payload => pure payload
    | .error message => throwError "{message}"
  return toExpr (payload.contentId, payload.descriptor.compress, base64Encode payload.wasm.bytes)

end Lean.Vir.Infoview.Internal
