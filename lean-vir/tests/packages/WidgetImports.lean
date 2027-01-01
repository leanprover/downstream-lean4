/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Vir.Infoview.Widget
public import WidgetBodyFacade
meta import WidgetBodyFacade

public section
open Lean.Vir Lean.Vir.React Lean.Vir.Infoview
open scoped Lean.Vir.Js

namespace Demo

def View : RuntimeM (FunctionComponent PanelWidgetProps) :=
  FunctionComponent.ofLean fun _ => do Node.text (← WidgetBodyFacade.value.toJs)

vir_proof_widget View

def props : WidgetProps := { widgetProps with wasmPath := "web/public/vir-upstream.wasm" }

end Demo

show_panel_widgets [local Lean.Vir.Infoview.widget with Demo.props]
example : True := by trivial

#eval IO.FS.writeBinFile "embedded-widget.js" Lean.Vir.Infoview.widget.javascript.toUTF8
#eval IO.FS.writeFile "generated-widget.js" Demo.widget.javascript
#eval IO.FS.writeFile "dynamic-widget.js" Lean.Vir.Infoview.embeddedWidget.javascript
#eval IO.FS.writeFile "widget-fingerprint.txt" Demo.widgetProps.irPackage.fingerprint
