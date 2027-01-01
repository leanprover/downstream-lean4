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
  /-- Leave empty for the runtime RPC included by `Vir.Infoview`. With only
  `Vir.Infoview.Widget`, supply the project-relative Wasm path explicitly. -/
  wasmPath : String := ""
  irPackage : IRPackage
  setupHint : String := ""
  deriving Server.RpcEncodable

private def shellSource : String × String :=
  include_vir_runtime_js_with_id "../../.vir-generated/VirResourceRuntime.virres" "infoviewWidget"

@[widget_module]
def widget : Widget.Module where
  javascript := shellSource.2

private def shellImports : String :=
  "import { createElement } from 'react';\n" ++
  s!"import Shell from 'widget_module:hash,{widget.javascriptHash.val}';\n"

/-- Stable default component for custom panels that pass the current program
and host props at render time. Leave `runtimeContentId` to the wrapper, which
pins the embedded runtime to the pack that supplied the shell. An explicit
Wasm path still selects the project asset. -/
@[widget_module]
def embeddedWidget : Widget.Module where
  javascript := shellImports ++
    "const runtimeContentId = " ++ (Json.str shellSource.1).compress ++ ";\n" ++
    "export default props => createElement(Shell, props.wasmPath ? props : { ...props, runtimeContentId });\n"

/-- A small Infoview module that supplies fixed, reference-free props to the
shared shell. Lean sends empty props for a bare `show_panel_widgets` entry. -/
def widgetModule (props : WidgetProps) : Widget.Module where
  javascript :=
    let encoded := (Server.RpcEncodable.rpcEncode props).run' {}
    let config := if props.wasmPath.isEmpty then
      encoded.setObjVal! "runtimeContentId" (.str shellSource.1)
    else encoded
    shellImports ++
    "const config = " ++ config.compress ++ ";\n" ++
    "export default props => createElement(Shell, { ...props, ...config });\n"

end Lean.Vir.Infoview
