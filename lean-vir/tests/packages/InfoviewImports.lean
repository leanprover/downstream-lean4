/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Vir.Infoview

public section
open Lean.Vir Lean.Vir.React Lean.Vir.Infoview
open scoped Lean.Vir.Js

namespace MyWidget

@[server_rpc_method]
meta def greeting (_ : Unit) : Lean.Server.RequestM (Lean.Server.RequestTask String) :=
  Lean.Server.RequestM.asTask do return "Hello from Lean RPC"

def View : RuntimeM (FunctionComponent PanelWidgetProps) :=
  FunctionComponent.ofLean fun _ => do
    let session ← useRpcSession
    js#let (text, setText) ← Hooks.useState (α := Js.String) (← js#"Waiting")
    Hooks.useEffect (deps := ← deps#[session]) fun signal => do
      let options ← ClientRequestOptions.empty
      options.setAbortSignal signal
      let reply : Js.Promise Js.String ←
        session.callWithOptions (← js#"MyWidget.greeting") (← Js.Object.empty) options
      let update (label : Js.String) := Js.Function.callVoid setText (SetStateAction.ofValue label)
      let _ ← Browser.DomM.onSettled reply (fun label => do update label)
        (fun _ => do update (← js#"Request failed")) (signal := signal)
    Node.text text

vir_proof_widget View
end MyWidget

#check Lean.Vir.Infoview.readRuntime
#guard MyWidget.widgetProps.wasmPath.isEmpty
#guard MyWidget.widget.javascript.utf8ByteSize < 1024

show_panel_widgets [local MyWidget.widget]

example (p : Prop) (h : p) : p := by
  exact h
