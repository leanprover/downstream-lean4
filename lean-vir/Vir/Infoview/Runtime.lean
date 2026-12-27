/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Infoview.Assets
public meta import Vir.Infoview.Assets
public meta import Vir.Resources.Runtime
public meta import Vir.Resources.Members

public section

namespace Lean.Vir.Infoview
open Lean Server

/-- The selected runtime envelope and its Wasm payload, without the other files. -/
meta structure RuntimeResponse where
  contentId : String
  descriptor : Json
  wasmBase64 : String
  deriving Server.RpcEncodable

-- Lake already checked the complete pack. The shell alone does not retain the carrier.
private meta def encodeRuntime : Except String RuntimeResponse := do
  let payload ← _root_.Vir.Resources.Runtime.bundle.runtimePayload
  return {
    contentId := payload.contentId
    descriptor := payload.descriptor
    wasmBase64 := base64Encode payload.wasm.bytes
  }

-- The pack is immutable for the life of the imported module. Keep encoding
-- lazy for non-widget users and share the result across RPC sessions.
private meta initialize runtimeResponse : Thunk (Except String RuntimeResponse) ←
  pure (Thunk.mk fun _ => encodeRuntime)

/-- Serve the runtime embedded with this build. The request takes no path. -/
@[server_rpc_method]
meta def readRuntime (_ : Unit) : RequestM (RequestTask RuntimeResponse) :=
  RequestM.asTask do
    match runtimeResponse.get with
    | .ok response => return response
    | .error message => throwThe RequestError { code := .internalError, message }

end Lean.Vir.Infoview
