/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Infoview
public meta import Vir.Infoview.Assets
public meta import Vir.Resources.Runtime
public meta import Vir.Resources.Validate

public section

namespace Lean.Vir.Infoview
open Lean Server

/-- The selected runtime envelope and its Wasm payload, without the other files. -/
meta structure RuntimeResponse where
  contentId : String
  descriptor : Json
  wasmBase64 : String
  deriving Server.RpcEncodable

-- Lake already checked the complete pack. Only this opt-in module retains it.
private meta def runtimeResponse : Except String RuntimeResponse := do
  let bundle := _root_.Vir.Resources.Runtime.bundle
  let some wasm := (bundle.entryPath? "wasm").bind bundle.file?
    | throw "VIR runtime pack has no Wasm payload"
  let some text := String.fromUTF8? (_root_.Vir.Resources.encodeDescriptor bundle.descriptor)
    | throw "Invalid UTF-8 in VIR runtime descriptor"
  return {
    contentId := bundle.contentId
    descriptor := ← Json.parse text
    wasmBase64 := base64Encode wasm.bytes
  }

/-- Serve the runtime embedded with this build. The request takes no path. -/
@[server_rpc_method]
meta def readRuntime (_ : Unit) : RequestM (RequestTask RuntimeResponse) :=
  RequestM.asTask do
    match runtimeResponse with
    | .ok response => return response
    | .error message => throwThe RequestError { code := .internalError, message }

end Lean.Vir.Infoview
