/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0 license. -/
module

public import Vir.Browser
-- Raw registrations are private to the UI helpers.
import all Vir.Browser.Generated.Events
import all Vir.Browser.Generated.Window

/-! VIR user interface helpers for DOM applications and component libraries. -/

public section

namespace Lean.Vir.UI
open Lean.Vir.Browser

/-- Why a `UI.addDismissLayer` registration was dismissed. -/
inductive DismissReason where
  | escape (event : Event)
  | outside (event : Event)

/-- An active registration on a document's shared dismiss stack.
Calling `remove` unregisters the layer immediately without invoking
`onDismiss`, and is idempotent. Aborting the owning `AbortSignal` also
unregisters the layer without invoking `onDismiss`. -/
structure DismissLayer where
  private mk ::
  private removeAction : DomM Unit

/-- Unregisters this dismiss layer immediately without invoking `onDismiss`.
Safe to call more than once or after the owning `AbortSignal` has aborted. -/
@[inline] def DismissLayer.remove (layer : DismissLayer) : DomM Unit :=
  layer.removeAction

/-- Registers a layer on `document`'s shared dismiss stack until `signal`
aborts or `DismissLayer.remove` is called.

Layers in the same document share one stack across DOM code, React portals,
and `UI.React.useDismiss`:
- An unhandled, non-repeat, non-composing `Escape` keydown event is delivered
  only to the topmost active layer through `onEscape`.
- `focusin` and `pointerdown` walk the original layers from top to bottom.
  Skip layers removed by earlier callbacks. A layer that stays open or a
  newly opened layer shields the layers below it from the current event.
- The stack ignores synchronous `focusin` during Escape focus restoration.
  Moving focus during outside dismissal starts a separate `focusin` walk.

Keep `onEscape` and `onOutside` as decision predicates returning `true` to
dismiss or `false` to stay open. Returning `true` removes the layer from the
stack synchronously before invoking `onDismiss reason` (at most once, and
skipped if `signal` aborted or `DismissLayer.remove` ran during the predicate).
Use `.escape event` or `.outside event` to inspect the original event and call
`event.preventDefault` when appropriate. An already aborted `signal` skips
registration and returns an inert handle. -/
def addDismissLayer (document : Document) (signal : AbortSignal)
    (onDismiss : DismissReason → DomM Unit)
    (onEscape : Event → DomM Bool := fun _ => pure true)
    (onOutside : Event → DomM Bool := fun _ => pure false) :
    DomM DismissLayer := do
  if ← signal.aborted then
    return { removeAction := pure () }
  let registration ← RuntimeRef.new (none : Option (Js.Function0 Unit))
  let takeAndUnregister : DomM Bool := do
    let some unregister ← registration.get | return false
    registration.set none
    unregister.callVoid
    return true
  let dismiss (reason : DismissReason) : DomM Unit := do
    if ← takeAndUnregister then
      unless ← signal.aborted do
        onDismiss reason
  let escape ← EventListener.ofLean fun event => do
    if ← onEscape event then dismiss (.escape event)
  let outside ← EventListener.ofLean fun event => do
    if ← onOutside event then dismiss (.outside event)
  let unregister ← Browser.Internal.addDismissLayer signal document escape outside
  registration.set (some unregister)
  return { removeAction := discard takeAndUnregister }

open scoped Lean.Vir.Js in
/-- Follow both elements and the anchor's window until cancellation.
The caller chooses when to position initially. An already aborted signal
skips observation without accessing either element. -/
def observeGeometry (anchor popup : Element) (update : DomM Unit)
    (signal : AbortSignal) : DomM Unit := do
  if ← signal.aborted then return
  let view ← Browser.Internal.observeResizeUntilAbort signal (← js#[anchor, popup]) update
  view.addEventListener "resize" (signal := signal) fun _ => update
  view.addEventListener "scroll" (capture := true) (signal := signal) fun _ => update

end Lean.Vir.UI
