/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Infoview
public import Vir.React
public import Vir.ProofWidgets.Jsx

/-!
The shell reuses the component factory's result and passes native Infoview
panel props when the cursor moves. To watch the heading change as you edit
`View`, [pin the preview](../../docs/guides/INFOVIEW.md#keep-a-preview-visible-while-editing-the-same-file)
at `intro h` below.

For a complete goal and local-context viewer, see `examples/VirNativeInfoview.lean`.
-/

public section

namespace ReactProofWidgetHello

open Lean.Vir Lean.Vir.React Lean.Vir.Infoview
open scoped Lean.Vir.Js

def View : RuntimeM (FunctionComponent PanelWidgetProps) :=
  FunctionComponent.ofLean fun props => do
  let position ← PanelWidgetProps.pos props
  let uri ← PanelPosition.uri position
  let goals ← PanelWidgetProps.goals props
  let isEmpty := (← Js.Array.length goals) == 0
  let target : ReactM Node := if isEmpty then
      jsx%{<pre>Move the cursor into a proof to see its first goal.</pre>}
    else do
      let goal ← Js.Array.get goals 0
      jsx%{<pre>⊢ {← CodeWithInfos.stripTags (← InteractiveGoal.type goal)}</pre>}
  jsx%{<section id="react-proof-hello">
    <h3>{← js#!"Hello from {uri}"}</h3>
    {target}
  </section>}

-- Derive the standard native-props factory and widget configuration.
vir_proof_widget View

end ReactProofWidgetHello

show_panel_widgets [local ReactProofWidgetHello.widget]

theorem proofWidgetHello_and_comm (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  constructor
  · exact h.right
  · exact h.left
