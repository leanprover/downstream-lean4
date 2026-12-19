/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0 license. -/
module

public import Vir.React.Core

public section

namespace Lean.Vir.React.Hooks
open Browser
open scoped Lean.Vir.Js

-- Reconcile the current refs and callbacks after every commit, including
-- when React reuses the same component for different input.
private def useDomEffect (install : DomM (Option (DomM Unit)))
    (deps : Option DependencyList := none)
    (hook : EffectCallback → Js.UndefinedOr DependencyList → ReactM Unit := useEffect) :
    ReactM Unit := do
  let setup ← Js.Function.ofLean0 <| DomM.toRuntime do
    let some cleanup ← install | return ← Js.UndefinedOr.undefined
    return Js.UndefinedOr.ofJs (← DomM.domAction cleanup)
  match deps with
  | none => hook setup (← Js.UndefinedOr.undefined)
  | some keys => hook setup (Js.UndefinedOr.ofJs keys)

private def listen (entries : Array (EventTarget × Js.String × EventListener × Bool)) :
    DomM (DomM Unit) := do
  for (target, name, listener, capture) in entries do
    target.addEventListener name listener capture
  return do
    for (target, name, listener, capture) in entries do
      target.removeEventListener name listener capture

private def itemIndex? (items : Array Element) (target : Element) : DomM (Option Nat) := do
  for item in items, i in [:items.size] do
    if ← Js.strictEqual item target then return some i
  return none

private structure Roving where
  root : Element
  members : Array Element
  restore : Option Element → DomM (Option Element)

private def rovingMembers (root : Element) (items : Js.String) : DomM (Array Element) := do
  let nested ← root.closest
    (← js#"a[href],button,input,select,textarea,[contenteditable]:not([contenteditable=false]),[role=textbox],[role=combobox]")
  if (Js.Nullable.toOption nested).isSome then return #[]
  let mut members := #[]
  for item in ← Js.NodeList.toLeanArray (← root.querySelectorAll items) do
    let some parent := Js.Nullable.toOption (← item.getParentElement) | continue
    unless ← Js.strictEqual parent root do continue
    unless (← HTMLElement.fromElement item).isSome do continue
    members := members.push item
  return members

private def Roving.matches (live : Roving) (root : Element) (members : Array Element) : DomM Bool := do
  unless live.members.size == members.size && (← Js.strictEqual live.root root) do return false
  for old in live.members, item in members do
    unless ← Js.strictEqual old item do return false
  return true

/-- Keep one matching direct child in the Tab order. Left/Right, Home and End
move focus without wrapping. The caller owns roles, activation and the selector
for eligible items. Interactive ancestors and nested controls keep their keys. -/
def useRovingFocus (group : Ref (Js.Nullable Element)) (items : Js.String) : ReactM Unit := do
  let stop ← useRef (← Js.Nullable.null (α := Element))
  let slot ← useRef (← Js.Nullable.null (α := JSL Roving))
  useDomEffect (deps := some (← js#[])) do
    return some <| do
      if let some value := Js.Nullable.toOption (← Ref.get slot) then
        Ref.set slot (← Js.Nullable.null)
        discard <| (← LeanRef.fromJSL value).restore none
  useDomEffect do
    let root := Js.Nullable.toOption (← Ref.get group)
    let members ← match root with
      | some el => rovingMembers el items
      | none => pure #[]
    let mut retained := none
    if let some value := Js.Nullable.toOption (← Ref.get slot) then
      let live ← LeanRef.fromJSL value
      if let some el := root then
        if ← live.matches el members then return none
      Ref.set slot (← Js.Nullable.null)
      let active := Js.Nullable.toOption (← (← Document.current).getActiveElement)
      retained ← live.restore active
    if let some kept := retained then
      if (← itemIndex? members kept).isNone then kept.removeAttribute (← js#"tabindex")
    let some root := root | do
      Ref.set stop (← Js.Nullable.null)
      return none
    let tab ← js#"tabindex"
    let mut previous := #[]
    let mut initial := none
    for item in members do
      let mut old := Js.Nullable.toOption (← item.getAttribute tab)
      if let some kept := retained then
        if ← Js.strictEqual item kept then old := none
      if let some value := old then
        if initial.isNone && (← JsValue.toString value) == "0" then initial := some item
      previous := previous.push (item, old)
    let mut selected := initial <|> members[0]?
    for choice in [← Ref.get stop, ← (← Document.current).getActiveElement] do
      if let some item := Js.Nullable.toOption choice then
        if (← itemIndex? members item).isSome then selected := some item
    let some current := selected | do
      Ref.set stop (← Js.Nullable.null)
      return none
    let zero ← js#"0"
    let skip ← js#"-1"
    for item in members do
      item.setAttribute tab (if ← Js.strictEqual item current then zero else skip)
    Ref.set stop (Js.Nullable.ofJs current)
    let focus ← EventListener.ofLean fun event => do
      let some target ← event.targetOption | return
      if (← itemIndex? members target).isNone then return
      if let some prior := Js.Nullable.toOption (← Ref.get stop) then
        if ← Js.strictEqual prior target then return
        prior.setAttribute tab skip
      target.setAttribute tab zero
      Ref.set stop (Js.Nullable.ofJs target)
    let move ← EventListener.ofLean fun event => do
      let some raw ← KeyboardEvent.fromEvent event | return
      let key ← JsValue.toString (← raw.getKey)
      unless key ∈ ["ArrowLeft", "ArrowRight", "Home", "End"] do return
      -- Holding an arrow should keep moving focus. Activation owns repeat policy.
      if (← event.getDefaultPrevented) || (← raw.getIsComposing) ||
          (← raw.getAltKey) || (← raw.getCtrlKey) || (← raw.getMetaKey) ||
          (← raw.getShiftKey) then return
      let some target ← event.targetOption | return
      let some index ← itemIndex? members target | return
      let next := match key with
        | "ArrowLeft" => index - 1
        | "ArrowRight" => min (members.size - 1) (index + 1)
        | "Home" => 0
        | _ => members.size - 1
      if next == index then return
      let some item := members[next]? | return
      let some html ← HTMLElement.fromElement item | return
      event.preventDefault
      html.focus
    let dispose ← listen #[
      (root.toEventTarget, ← js#"keydown", move, false),
      (root.toEventTarget, ← js#"focusin", focus, false)]
    let restore := fun (active : Option Element) => do
      dispose
      let mut kept := none
      for (item, old) in previous do
        if let some value := old then item.setAttribute tab value
        else
          -- Dropping tabindex from a reused, focused span would blur it.
          if let some focused := active then
            if ← Js.strictEqual item focused then
              kept := some item
              continue
          item.removeAttribute tab
      return kept
    let live : Roving := { root, members, restore }
    Ref.set slot (Js.Nullable.ofJs (← LeanRef.toJSL live))
    return none

private def containsTarget (ref : Ref (Js.Nullable Element)) (target : Element) : DomM Bool := do
  let some root := Js.Nullable.toOption (← Ref.get ref) | return false
  DOMNode.contains root target

/-- While open, dismiss on an unhandled Escape or when focus or a pointer press
moves outside both the anchor and its popup. Escape returns focus to the anchor
only if the popup owned focus. The last layer opened in the document gets
the first Escape. Set `consumeEscape` for a tooltip that should also claim
Escape when focus is elsewhere. Optionally pass `pressState`, a dedicated ref
that is set while the current popup is being pressed and cleared on release,
cancellation, close, popup replacement or teardown. This lets a parent blur
handler recognize a popup text selection before focus moves. Pass a focusable
anchor. -/
def useDismiss (anchor popup : Ref (Js.Nullable Element)) (active : Bool)
    (dismiss : DomM Unit) (consumeEscape : Bool := false)
    (pressState : Option (Ref (Js Bool)) := none) : ReactM Unit := do
  let latest ← useRef (← Js.Nullable.null (α := Js.Function0 Unit))
  let consume ← useRef (← JsValue.ofBool consumeEscape)
  let pressedPopup ← useRef (← Js.Nullable.null (α := Element))
  let clearPress : DomM Unit := do
    Ref.set pressedPopup (← Js.Nullable.null)
    if let some state := pressState then
      Ref.set state (← JsValue.ofBool false)
  -- A second key can arrive before passive effects run, especially on Preact.
  -- Publish the callback and subscribe during the same commit.
  useDomEffect (hook := useBrowserLayoutEffect) do
    Ref.set latest (Js.Nullable.ofJs (← DomM.domAction dismiss))
    Ref.set consume (← JsValue.ofBool consumeEscape)
    -- A ref can keep its identity while React replaces the popup node. Retire a
    -- press tied to the old node in the same commit, before later blur events.
    if active then
      if let some previous := Js.Nullable.toOption (← Ref.get pressedPopup) then
        match Js.Nullable.toOption (← Ref.get popup) with
        | some current =>
          unless ← Js.strictEqual previous current do clearPress
        | none => clearPress
    return none
  let pressDependency ← Js.Nullable.ofOption pressState
  let deps ← js#[Js.erase anchor, Js.erase popup, Js.erase (← JsValue.ofBool active),
    Js.erase pressDependency]
  useDomEffect (deps := some deps) (hook := useBrowserLayoutEffect) do
    unless active do
      clearPress
      return none
    -- A single outside click can produce both pointerdown and focusin.
    let registration ← RuntimeRef.new (none : Option (Js.Function0 Unit))
    let close : DomM Unit := do
      let some unregister ← registration.get | return
      registration.set none
      -- Retire before calling user code. The document can now check the
      -- parent for the same outside press even if React defers the update.
      Js.Function.call0Void unregister
      clearPress
      if let some action := Js.Nullable.toOption (← Ref.get latest) then
        Js.Function.call0Void action
    let doc ← Document.current
    let escape ← EventListener.ofLean fun event => do
      let claim ← JsValue.toBool (← Ref.get consume)
      if claim then event.preventDefault
      if let some focused := Js.Nullable.toOption (← doc.getActiveElement) then
        let inside ← containsTarget popup focused
        if !claim && (inside || (← containsTarget anchor focused)) then event.preventDefault
        if inside then
          if let some origin := Js.Nullable.toOption (← Ref.get anchor) then
            if let some html ← HTMLElement.fromElement origin then html.focus
      close
    -- Focus can move to a containing dialog before :hover is updated.
    let press ← EventListener.ofLean fun event => do
      let some target ← event.targetOption | clearPress; return
      let some surface := Js.Nullable.toOption (← Ref.get popup) | clearPress; return
      let inside ← DOMNode.contains surface target
      if inside then Ref.set pressedPopup (Js.Nullable.ofJs surface)
      else Ref.set pressedPopup (← Js.Nullable.null)
      if let some state := pressState then
        Ref.set state (← JsValue.ofBool inside)
    let release ← EventListener.ofLean fun _ => clearPress
    let outside ← EventListener.ofLean fun event => do
      let some target ← event.targetOption | return
      if (← containsTarget anchor target) || (← containsTarget popup target) then return
      -- A press on selectable text can focus a surrounding dialog or the page.
      if let some surface := Js.Nullable.toOption (← Ref.get popup) then
        if let some pressed := Js.Nullable.toOption (← Ref.get pressedPopup) then
          if ← Js.strictEqual pressed surface then
            if ← DOMNode.contains target surface then return
            if let some origin := Js.Nullable.toOption (← Ref.get anchor) then
              if ← DOMNode.contains target origin then return
      close
    let unregister ← Browser.Internal.addDismissLayer doc escape outside
    registration.set (some unregister)
    let dispose ← listen #[
      (doc.toEventTarget, ← js#"pointerdown", press, true),
      (doc.toEventTarget, ← js#"pointerup", release, true),
      (doc.toEventTarget, ← js#"pointercancel", release, true)]
    return some <| do
      Js.Function.call0Void unregister
      dispose
      clearPress

private def setPixels (style : CSSStyleDeclaration) (name : Js.String) (n : Float) : DomM Unit := do
  style.setProperty name (Js.Nullable.ofJs (← JsValue.ofString s!"{n}px"))

private def limit (authored available : String) : DomM (Js.Nullable Js.String) := do
  let value := if authored == "none" then available else s!"min({authored}, {available})"
  return Js.Nullable.ofJs (← JsValue.ofString value)

private def place (anchor popup : Element) (style : CSSStyleDeclaration)
    (maxHeight : String) : DomM Unit := do
  let viewport ← Window.current
  let width ← viewport.getInnerWidth
  let height ← viewport.getInnerHeight
  let rect ← anchor.getBoundingClientRect
  let left ← DOMRectReadOnly.getLeft rect
  let top ← DOMRectReadOnly.getTop rect
  let bottom ← DOMRectReadOnly.getBottom rect
  let gap := 8.0
  let above := top - gap
  let below := height - bottom - gap
  -- Even an oversized popup should leave its own trigger clickable.
  let available := max 0 (max above below - gap)
  style.setProperty (← js#"max-height") (← limit maxHeight s!"{available}px")
  let box ← popup.getBoundingClientRect
  let w ← DOMRectReadOnly.getWidth box
  let h ← DOMRectReadOnly.getHeight box
  let y := if h + gap ≤ below || below ≥ above then bottom + gap else above - h
  setPixels style (← js#"left") (max gap (min left (width - w - gap)))
  setPixels style (← js#"top") (max gap (min y (height - h - gap)))

private structure Floating where
  origin : Element
  surface : Element
  update : Bool → DomM Unit → DomM Unit
  position : DomM Unit
  cleanup : DomM Unit

-- A drag ending outside the popup can still leave text selected for copying.
private def hasSelection (surface : Element) : DomM Bool := do
  let selection ← Js.Object.callMethod (Js.erase (← Window.current)) (← js#"getSelection") (← js#[])
  if ← Js.strictEqual selection (Js.erase (← Js.Nullable.null (α := Js.Object))) then return false
  let some collapsed ← Js.cast? (target := Js Bool) (← Js.Object.get selection (← js#"isCollapsed"))
    | return false
  if ← JsValue.toBool collapsed then return false
  let result ← Js.Object.callMethod selection (← js#"containsNode")
    (← js#[Js.erase surface, Js.erase (← JsValue.ofBool true)])
  let some hit ← Js.cast? (target := Js Bool) result | return false
  JsValue.toBool hit

private def attachFloating (origin surface : Element) (pointerOpened : Bool) (onLeave : DomM Unit) :
    DomM (Option Floating) := do
  let some inlineStyle ← ElementCSSInlineStyle.fromElement surface | return none
  let style ← inlineStyle.getStyle
  let computed ← (← Window.current).getComputedStyle surface
  let maxWidth ← JsValue.toString (← computed.getPropertyValue (← js#"max-width"))
  let maxHeight ← JsValue.toString (← computed.getPropertyValue (← js#"max-height"))
  let saved ← #["position", "left", "top", "max-width", "max-height",
      "overflow-x", "overflow-y", "box-sizing"].mapM fun name => do
    let key ← JsValue.ofString name
    return (key, ← style.getPropertyValue key)
  style.setProperty (← js#"position") (Js.Nullable.ofJs (← js#"fixed"))
  style.setProperty (← js#"box-sizing") (Js.Nullable.ofJs (← js#"border-box"))
  style.setProperty (← js#"max-width") (← limit maxWidth "calc(100vw - 16px)")
  style.setProperty (← js#"overflow") (Js.Nullable.ofJs (← js#"auto"))
  let position := place origin surface style maxHeight
  position
  let observer ← DomM.observeResize origin fun _ _ => position
  observer.observe surface
  let leaveAction ← RuntimeRef.new onLeave
  let pointer ← RuntimeRef.new pointerOpened
  let pending ← RuntimeRef.new (none : Option Timeout)
  let pressed ← RuntimeRef.new false
  let cancel : DomM Unit := do
    if let some timer ← pending.get then
      Timer.clearTimeout timer
      pending.set none
  let occupied : DomM Bool := do
    let keep ← js#":hover, :focus-within"
    let trigger ← if ← pointer.get then js#":hover" else pure keep
    return (← origin.matchesSelector trigger) || (← surface.matchesSelector keep)
  let schedule : DomM Unit := do
    cancel
    let timer ← Timer.setTimeout (do
      pending.set none
      if ← pressed.get then return
      unless ← occupied do (← leaveAction.get)) 140
    pending.set (some timer)
  let enter ← EventListener.ofLean fun _ => cancel
  let leave ← EventListener.ofLean fun _ => schedule
  let down ← EventListener.ofLean fun _ => pressed.set true
  let up ← EventListener.ofLean fun event => do
    if ← pressed.get then
      pressed.set false
      cancel
      if let some target ← event.targetOption then
        if ← DOMNode.contains surface target then return
      unless ← hasSelection surface do schedule
  let update ← EventListener.ofLean fun _ => position
  let window := (← Window.current).toEventTarget
  let dispose ← listen #[
    (window, ← js#"scroll", update, true),
    (window, ← js#"resize", update, false),
    (origin.toEventTarget, ← js#"pointerenter", enter, false),
    (surface.toEventTarget, ← js#"pointerenter", enter, false),
    (origin.toEventTarget, ← js#"pointerleave", leave, false),
    (surface.toEventTarget, ← js#"pointerleave", leave, false),
    (surface.toEventTarget, ← js#"pointerdown", down, true),
    (window, ← js#"pointerup", up, true),
    (window, ← js#"pointercancel", up, true)]
  let cleanup : DomM Unit := do
    cancel
    observer.disconnect
    dispose
    for (key, value) in saved do
      style.setProperty key (Js.Nullable.ofJs value)
  -- The pointer may have left before this effect ran. Apply the same grace
  -- period as a normal exit, once per opening, never on an unrelated render.
  let checkEntry : DomM Unit := do
    unless ← occupied do schedule
  if pointerOpened then checkEntry
  let refresh := fun (next : Bool) (action : DomM Unit) => do
    leaveAction.set action
    if next != (← pointer.get) then
      pointer.set next
      if next then checkEntry
  return some { origin, surface, update := refresh, position, cleanup }

/-- Position a portal popup outside clipping ancestors. Follow scroll, viewport
and element size changes. Allow a short pointer crossing between the two regions.
Keep the popup open for keyboard focus and while dragging to select its text.
Set `pointerOpened` for pointer previews so a previously focused trigger
does not keep them open. The caller owns the open state. -/
def useFloating (anchor popup : Ref (Js.Nullable Element)) (active : Bool)
    (onLeave : DomM Unit) (pointerOpened : Bool := false) : ReactM Unit := do
  -- Keep pending pointer travel and selection alive across unrelated renders.
  let slot ← useRef (← Js.Nullable.null (α := JSL Floating))
  let detach : DomM Unit := do
    if let some value := Js.Nullable.toOption (← Ref.get slot) then
      Ref.set slot (← Js.Nullable.null)
      (← LeanRef.fromJSL value).cleanup
  let lifetime ← Js.Function.ofLean0 <| DomM.toRuntime do
    return Js.UndefinedOr.ofJs (← DomM.domAction detach)
  useEffect lifetime (Js.UndefinedOr.ofJs (← js#[]))
  useDomEffect do
    let origin ← Ref.get anchor
    let surface ← Ref.get popup
    if active then
      if let some value := Js.Nullable.toOption (← Ref.get slot) then
        let live ← LeanRef.fromJSL value
        if (← Js.strictEqual origin (Js.Nullable.ofJs live.origin)) &&
            (← Js.strictEqual surface (Js.Nullable.ofJs live.surface)) then
          live.update pointerOpened onLeave
          live.position
          return none
    detach
    unless active do return none
    let some a := Js.Nullable.toOption origin | return none
    let some b := Js.Nullable.toOption surface | return none
    if let some live ← attachFloating a b pointerOpened onLeave then
      Ref.set slot (Js.Nullable.ofJs (← LeanRef.toJSL live))
    return none

end Lean.Vir.React.Hooks
