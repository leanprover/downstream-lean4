/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Infoview.Client.Types

public section

namespace Lean.Vir.Infoview

/-- Exact upstream `PanelWidgetProps`; no VIR-owned props record is introduced. -/
@[vir_js_interface]
structure PanelWidgetProps extends Js.ObjectRef where
  private mk ::

@[inline] def PanelWidgetProps.unsafeFromHandle (handle : JsHandle) : PanelWidgetProps :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView PanelWidgetProps where
  toHandle := fun value => value.handle
  unsafeFromHandle := PanelWidgetProps.unsafeFromHandle

@[inline] instance : CoeOut PanelWidgetProps Js.ObjectRef where
  coe := PanelWidgetProps.toObjectRef

/-- Exact upstream infoview `DocumentPosition`. -/
@[vir_js_interface]
structure PanelPosition extends Js.ObjectRef where
  private mk ::

@[inline] def PanelPosition.unsafeFromHandle (handle : JsHandle) : PanelPosition :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView PanelPosition where
  toHandle := fun value => value.handle
  unsafeFromHandle := PanelPosition.unsafeFromHandle

@[inline] instance : CoeOut PanelPosition Js.ObjectRef where
  coe := PanelPosition.toObjectRef

/-- Exact upstream `InteractiveGoal` object. -/
@[vir_js_interface]
structure InteractiveGoal extends Js.ObjectRef where
  private mk ::

@[inline] def InteractiveGoal.unsafeFromHandle (handle : JsHandle) : InteractiveGoal :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView InteractiveGoal where
  toHandle := fun value => value.handle
  unsafeFromHandle := InteractiveGoal.unsafeFromHandle

@[inline] instance : CoeOut InteractiveGoal Js.ObjectRef where
  coe := InteractiveGoal.toObjectRef

/-- Exact upstream RPC result containing the native array of interactive goals. -/
@[vir_js_interface]
structure InteractiveGoals extends Js.ObjectRef where
  private mk ::

@[inline] def InteractiveGoals.unsafeFromHandle (handle : JsHandle) : InteractiveGoals :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView InteractiveGoals where
  toHandle := fun value => value.handle
  unsafeFromHandle := InteractiveGoals.unsafeFromHandle

@[inline] instance : CoeOut InteractiveGoals Js.ObjectRef where
  coe := InteractiveGoals.toObjectRef

/-- Exact upstream `InteractiveTermGoal` object. -/
@[vir_js_interface]
structure InteractiveTermGoal extends Js.ObjectRef where
  private mk ::

@[inline] def InteractiveTermGoal.unsafeFromHandle (handle : JsHandle) : InteractiveTermGoal :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView InteractiveTermGoal where
  toHandle := fun value => value.handle
  unsafeFromHandle := InteractiveTermGoal.unsafeFromHandle

@[inline] instance : CoeOut InteractiveTermGoal Js.ObjectRef where
  coe := InteractiveTermGoal.toObjectRef

/-- Exact upstream `InteractiveHypothesisBundle` object. -/
@[vir_js_interface]
structure InteractiveHypothesisBundle extends Js.ObjectRef where
  private mk ::

@[inline] def InteractiveHypothesisBundle.unsafeFromHandle (handle : JsHandle) : InteractiveHypothesisBundle :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView InteractiveHypothesisBundle where
  toHandle := fun value => value.handle
  unsafeFromHandle := InteractiveHypothesisBundle.unsafeFromHandle

@[inline] instance : CoeOut InteractiveHypothesisBundle Js.ObjectRef where
  coe := InteractiveHypothesisBundle.toObjectRef

/-- Exact upstream `CodeWithInfos` tagged-text value. -/
@[vir_js_interface]
structure CodeWithInfos extends Js.ObjectRef where
  private mk ::

@[inline] def CodeWithInfos.unsafeFromHandle (handle : JsHandle) : CodeWithInfos :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView CodeWithInfos where
  toHandle := fun value => value.handle
  unsafeFromHandle := CodeWithInfos.unsafeFromHandle

@[inline] instance : CoeOut CodeWithInfos Js.ObjectRef where
  coe := CodeWithInfos.toObjectRef

/-- Exact upstream type-popup response, including nested tagged code and documentation. -/
@[vir_js_interface]
structure InfoPopup extends Js.ObjectRef where
  private mk ::

@[inline] def InfoPopup.unsafeFromHandle (handle : JsHandle) : InfoPopup :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView InfoPopup where
  toHandle := fun value => value.handle
  unsafeFromHandle := InfoPopup.unsafeFromHandle

@[inline] instance : CoeOut InfoPopup Js.ObjectRef where
  coe := InfoPopup.toObjectRef

/-- Native infoview editor connection and API receivers. -/
@[vir_js_interface]
structure EditorConnection extends Js.ObjectRef where
  private mk ::

@[inline] def EditorConnection.unsafeFromHandle (handle : JsHandle) : EditorConnection :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView EditorConnection where
  toHandle := fun value => value.handle
  unsafeFromHandle := EditorConnection.unsafeFromHandle

@[inline] instance : CoeOut EditorConnection Js.ObjectRef where
  coe := EditorConnection.toObjectRef
@[vir_js_interface]
structure EditorApi extends Js.ObjectRef where
  private mk ::

@[inline] def EditorApi.unsafeFromHandle (handle : JsHandle) : EditorApi :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView EditorApi where
  toHandle := fun value => value.handle
  unsafeFromHandle := EditorApi.unsafeFromHandle

@[inline] instance : CoeOut EditorApi Js.ObjectRef where
  coe := EditorApi.toObjectRef

/-- Native LSP document/position pair accepted by EditorApi.insertText. -/
@[vir_js_interface]
structure TextDocumentPositionParams extends Js.ObjectRef where
  private mk ::

@[inline] def TextDocumentPositionParams.unsafeFromHandle (handle : JsHandle) : TextDocumentPositionParams :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView TextDocumentPositionParams where
  toHandle := fun value => value.handle
  unsafeFromHandle := TextDocumentPositionParams.unsafeFromHandle

@[inline] instance : CoeOut TextDocumentPositionParams Js.ObjectRef where
  coe := TextDocumentPositionParams.toObjectRef

/-- Native 'here' | 'above' string union. -/
@[vir_js_interface]
structure TextInsertKind where
  private mk ::
  handle : JsHandle

@[inline] def TextInsertKind.unsafeFromHandle (handle : JsHandle) : TextInsertKind :=
  ⟨handle⟩

@[inline] instance : JsHandleView TextInsertKind where
  toHandle := TextInsertKind.handle
  unsafeFromHandle := TextInsertKind.unsafeFromHandle

end Lean.Vir.Infoview
