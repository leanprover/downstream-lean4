/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean.Widget
public meta import Lean.Widget
public import Vir.Infoview.Package
public meta import Vir.Infoview.Package
public import Vir.Infoview.Panel
public import Vir.React
import Vir.Resources.Embed

public section

namespace Lean.Vir.Infoview

/--
Props for the minimal VIR infoview shell.

The component entry returns a native function component. React passes its native
panel props directly and supplies the surrounding infoview contexts. Removing UI
does not dispose the VIR runtime; surviving callbacks and JSL retain their
original generation.
-/
structure WidgetProps where
  /-- Leave empty to use the RPC registered by `Vir.Infoview.Runtime`. -/
  wasmPath : String := ""
  irPackage : IRPackage
  setupHint : String := ""
  deriving Server.RpcEncodable

namespace WidgetProps

/-- Default repo-local WASM path used by the live examples. -/
def defaultWasmPath : String :=
  "web/public/vir-upstream.wasm"

/-- Default setup hint shown by the JavaScript shell when loading fails. -/
def defaultSetupHint : String :=
  "Run `npm run build:demo` to refresh the local runtime pack and web/public/vir-upstream.wasm. For an unpublished checkout, set VIR_RUNTIME_PACK to build/upstream-probe/runtime.virres before restarting the Lean server."

end WidgetProps

/--
Declare a panel widget and capture its package inputs at this command. Creates
`createComponent`, `irPackage` and `widgetProps`. Later proof/context changes reuse
the fingerprint; edits affecting this definition recompute it. Package bytes are
emitted on demand by the server, using the retained inputs.
-/
elab "vir_proof_widget " component:term : command => do
  let ns ← getCurrNamespace
  if ns.isAnonymous then
    throwError "`vir_proof_widget` must be used inside a namespace"
  let componentIdent := mkIdent `createComponent
  let irPackageIdent := mkIdent `irPackage
  let propsIdent := mkIdent `widgetProps
  let root := ns ++ `createComponent
  let componentName : TSyntax `str := ⟨Syntax.mkStrLit root.toString⟩
  Lean.Elab.Command.elabCommand (← `(
    def $componentIdent : Lean.Vir.RuntimeM
        (Lean.Vir.React.FunctionComponent Lean.Vir.Infoview.PanelWidgetProps) := $component))
  let (fingerprint, package) ← match ← prepareWidgetPackage (← getFileName) (← getEnv) root with
    | .ok result => pure result
    | .error message => throwError "{message}"
  modifyEnv fun env => widgetPackages.addEntry env (root, fingerprint, package)
  let fingerprint : TSyntax `str := ⟨Syntax.mkStrLit fingerprint⟩
  Lean.Elab.Command.elabCommand (← `(
    def $irPackageIdent : Lean.Vir.Infoview.IRPackage :=
      { entry := $componentName, fingerprint := $fingerprint }))
  Lean.Elab.Command.elabCommand (← `(
    def $propsIdent : Lean.Vir.Infoview.WidgetProps where
      wasmPath := Lean.Vir.Infoview.WidgetProps.defaultWasmPath
      irPackage := $irPackageIdent
      setupHint := Lean.Vir.Infoview.WidgetProps.defaultSetupHint))

@[widget_module]
def widget : Widget.Module where
  javascript :=
    include_vir_runtime_js "../../.vir-generated/VirResourceRuntime.virres" "infoviewWidget"

end Lean.Vir.Infoview
