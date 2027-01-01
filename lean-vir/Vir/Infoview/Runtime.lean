/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Infoview.Assets
public meta import Vir.Infoview.Assets
meta import Vir.Infoview.RuntimeData

public section

namespace Lean.Vir.Infoview
open Lean Server

/-- The selected runtime envelope and its Wasm payload, without the other files. -/
meta structure RuntimeResponse where
  contentId : String
  descriptor : Json
  wasmBase64 : String
  deriving Server.RpcEncodable

-- Only parse the small structural descriptor on first use in this worker.
private meta initialize runtimeResponse : Thunk (Except String RuntimeResponse) ←
  pure <| Thunk.mk fun _ => do
    let (contentId, descriptor, wasmBase64) := Internal.runtimeFields
    return { contentId, descriptor := ← Json.parse descriptor, wasmBase64 }

/-- Serve the runtime embedded with this build. The request takes no path. -/
@[server_rpc_method]
meta def readRuntime (_ : Unit) : RequestM (RequestTask RuntimeResponse) :=
  RequestM.asTask do
    match runtimeResponse.get with
    | .ok response => return response
    | .error message => throwThe RequestError { code := .internalError, message }

end Lean.Vir.Infoview
