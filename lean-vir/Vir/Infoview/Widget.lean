/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Infoview.Shell
public meta import Vir.Infoview.Shell
public import Vir.Infoview.Panel
public import Vir.React

public section

namespace Lean.Vir.Infoview

/--
Declare a panel widget and capture its package inputs at this command. Creates
`createComponent`, `irPackage`, `widgetProps` and `widget`. Later proof edits reuse
the fingerprint. The server emits package bytes on demand from the retained inputs.

If the factory uses an imported view, add `meta import MyApp.View` alongside
its ordinary import here. Lake then rebuilds the widget when a private helper
of that view changes.
-/
elab "vir_proof_widget " component:term : command => do
  let ns ← getCurrNamespace
  if ns.isAnonymous then
    throwError "`vir_proof_widget` must be used inside a namespace"
  let componentIdent := mkIdent `createComponent
  let irPackageIdent := mkIdent `irPackage
  let propsIdent := mkIdent `widgetProps
  let widgetIdent := mkIdent `widget
  let root := ns ++ `createComponent
  let componentName : TSyntax `str := ⟨Syntax.mkStrLit root.toString⟩
  Lean.Elab.Command.elabCommand (← `(
    def $componentIdent : Lean.Vir.RuntimeM
        (Lean.Vir.React.FunctionComponent Lean.Vir.Infoview.PanelWidgetProps) := $component))
  let (fingerprint, package) ← match ← prepareWidgetPackage (← getFileName) (← getEnv) root with
    | .ok result => pure result
    | .error error => throwError "{error.report}"
  modifyEnv fun env => widgetPackages.addEntry env (root, fingerprint, package)
  let fingerprint : TSyntax `str := ⟨Syntax.mkStrLit fingerprint⟩
  Lean.Elab.Command.elabCommand (← `(
    def $irPackageIdent : Lean.Vir.Infoview.IRPackage :=
      { entry := $componentName, fingerprint := $fingerprint }))
  Lean.Elab.Command.elabCommand (← `(
    def $propsIdent : Lean.Vir.Infoview.WidgetProps where
      irPackage := $irPackageIdent))
  Lean.Elab.Command.elabCommand (← `(
    @[widget_module]
    def $widgetIdent : Lean.Widget.Module :=
      Lean.Vir.Infoview.widgetModule $propsIdent))

end Lean.Vir.Infoview
