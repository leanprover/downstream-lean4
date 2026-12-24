/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0 license. -/
module

public import Vir.React.Core

public section

namespace Lean.Vir.React.Hooks
open Browser
open scoped Lean.Vir.Js

-- The owner chooses the lifetime. Read nodes after all sibling refs commit,
-- even when a stable ref points at a replacement node.
private def useAttachment {α : Type}
    (connect : (AbortSignal → DomM Unit) → ReactM Unit)
    (update : AbortSignal → RuntimeRef (Option α) → DomM Unit) : ReactM Unit := do
  let slot ← useRef (← Js.Nullable.null (α := JSL (AbortSignal × RuntimeRef (Option α))))
  connect fun signal => do
    let state ← RuntimeRef.new (none : Option α)
    Ref.Internal.resetOnDispose slot signal (← Js.Nullable.null)
    Ref.set slot (Js.Nullable.ofJs (← LeanRef.toJSL (signal, state)))
  useEffect do
    let some value := Js.Nullable.toOption (← Ref.get slot) | return none
    let (signal, state) ← LeanRef.fromJSL value
    update signal state
    return none

private def itemIndex? (items : Array Element) (target : Element) : DomM (Option Nat) := do
  for item in items, i in [:items.size] do
    if ← Js.strictEqual item target then return some i
  return none

private structure Roving where
  dispose : Js.Function0 Unit
  root : Element
  members : Array Element
  absent : Array (Element × Js.Function0 Unit)

private def rovingMembers (root : Element) (items : Js.String) : DomM (Array Element) := do
  let nested ← root.closest
    (← js#"a[href],button,input,select,textarea,[contenteditable]:not([contenteditable=false]),[role=textbox],[role=combobox]")
  if (Js.Nullable.toOption nested).isSome then return #[]
  let mut members := #[]
  for item in ← Js.NodeList.toLeanArray (← root.querySelectorAll items) do
    let some parent := Js.Nullable.toOption (← item.getParentElement) | continue
    unless ← Js.strictEqual parent root do continue
    unless (← item.as? HTMLElement).isSome do continue
    members := members.push item
  return members

private def Roving.matches (live : Roving) (root : Element) (members : Array Element) : DomM Bool := do
  unless live.members.size == members.size && (← Js.strictEqual live.root root) do return false
  for old in live.members, item in members do
    unless ← Js.strictEqual old item do return false
  return true

-- Removing tabindex from a reused, focused span would blur it. Give the
-- new attachment responsibility for restoring its original absence before
-- disarming the old cleanup, even if teardown or a later DOM call throws.
private def Roving.transferFocus? (live : Roving) (members : Array Element)
    (signal : AbortSignal) (tab : Js.String) : DomM (Option (Element × Js.Function0 Unit)) := do
  let some focused := Js.Nullable.toOption (← (← Document.current).getActiveElement) | return none
  unless (← itemIndex? members focused).isSome do return none
  for (item, forget) in live.absent do
    if ← Js.strictEqual item focused then
      let next ← Browser.Internal.restoreAttribute signal item tab (← Js.Nullable.null)
      Js.Function.call0Void forget
      return some (item, next)
  return none

/-- Keep one matching direct child in the Tab order. Left/Right, Home and End
move focus without wrapping. The caller owns roles, activation and the selector
for eligible items. Interactive ancestors and nested controls keep their keys. -/
def useRovingFocus (group : Ref (Js.Nullable Element)) (items : Js.String) : ReactM Unit := do
  let stop ← useRef (← Js.Nullable.null (α := Element))
  -- Keep the tab stops across a Suspense hide. Rebuilding the group would
  -- rewrite every item's tabindex and could disturb focus.
  let connect := fun (start : AbortSignal → DomM Unit) => do
    useEffect (deps := ← deps#[]) start
  useAttachment (α := Roving) connect fun parent slot => do
    let root := Js.Nullable.toOption (← Ref.get group)
    let members ← match root with
      | some el => rovingMembers el items
      | none => pure #[]
    let previous ← slot.get
    if let (some live, some el) := (previous, root) then
      if ← live.matches el members then return
    let detach : DomM Unit := do
      if let some live := previous then
        slot.set none
        Js.Function.call0Void live.dispose
    let (some root, some first) := (root, members[0]?) | do
      detach
      Ref.set stop (← Js.Nullable.null)
      return
    Browser.Internal.attach parent fun signal dispose => do
      let tab ← js#"tabindex"
      let retained ← match previous with
        | some live => live.transferFocus? members signal tab
        | none => pure none
      detach
      let mut absent := retained.toArray
      let mut initial := none
      for item in members do
        if let some (kept, _) := retained then
          if ← Js.strictEqual item kept then continue
        let old := Js.Nullable.toOption (← item.getAttribute tab)
        if let some value := old then
          if initial.isNone && (← JsValue.toString value) == "0" then initial := some item
        let forget ← Browser.Internal.restoreAttribute signal item tab (← Js.Nullable.ofOption old)
        if old.isNone then absent := absent.push (item, forget)
      let mut current := initial.getD first
      for choice in [← Ref.get stop, ← (← Document.current).getActiveElement] do
        if let some item := Js.Nullable.toOption choice then
          if (← itemIndex? members item).isSome then current := item
      let zero ← js#"0"
      let skip ← js#"-1"
      for item in members do
        item.setAttribute tab (if ← Js.strictEqual item current then zero else skip)
      let focus ← Browser.Internal.guardedListener signal fun event => do
        let some target ← event.targetOption | return
        if (← itemIndex? members target).isNone then return
        if let some prior := Js.Nullable.toOption (← Ref.get stop) then
          if ← Js.strictEqual prior target then return
          prior.setAttribute tab skip
        target.setAttribute tab zero
        Ref.set stop (Js.Nullable.ofJs target)
      let move ← Browser.Internal.guardedListener signal fun event => do
        let some raw ← event.as? KeyboardEvent | return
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
        let some html ← item.as? HTMLElement | return
        event.preventDefault
        html.focus
      root.toEventTarget.addEventListener (← js#"keydown") move (signal := signal)
      root.toEventTarget.addEventListener (← js#"focusin") focus (signal := signal)
      Ref.set stop (Js.Nullable.ofJs current)
      slot.set (some { dispose, root, members, absent })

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
  -- A second key can arrive before passive effects run.
  -- Publish the callback and subscribe during the same commit.
  useBrowserLayoutEffect do
    unless active do return none
    Ref.set latest (Js.Nullable.ofJs (← DomM.domAction dismiss))
    Ref.set consume (← JsValue.ofBool consumeEscape)
    -- A ref can keep its identity while React replaces the popup node. Retire a
    -- press tied to the old node in the same commit, before later blur events.
    if let some previous := Js.Nullable.toOption (← Ref.get pressedPopup) then
      match Js.Nullable.toOption (← Ref.get popup) with
      | some current =>
        unless ← Js.strictEqual previous current do clearPress
      | none => clearPress
    return none
  let pressDependency ← Js.Nullable.ofOption pressState
  let deps ← deps#[anchor, popup, ← JsValue.ofBool active, pressDependency]
  useBrowserLayoutEffect (deps := deps) fun signal => do
    unless active do
      clearPress
      return
    -- A child can move focus during layout before the parent publishes its
    -- next callback. Keep the previous callback until the layer disconnects.
    Ref.Internal.resetOnDispose latest signal (← Js.Nullable.null)
    Ref.Internal.resetOnDispose pressedPopup signal (← Js.Nullable.null)
    if let some state := pressState then Ref.Internal.resetOnDispose state signal (← JsValue.ofBool false)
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
            if let some html ← origin.as? HTMLElement then html.focus
      close
    -- Focus can move to a containing dialog before :hover is updated.
    let press ← Browser.Internal.guardedListener signal fun event => do
      let some target ← event.targetOption | clearPress; return
      let some surface := Js.Nullable.toOption (← Ref.get popup) | clearPress; return
      let inside ← DOMNode.contains surface target
      if inside then Ref.set pressedPopup (Js.Nullable.ofJs surface)
      else Ref.set pressedPopup (← Js.Nullable.null)
      if let some state := pressState then
        Ref.set state (← JsValue.ofBool inside)
    let release ← Browser.Internal.guardedListener signal fun _ => clearPress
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
    let unregister ← Browser.Internal.addDismissLayer signal doc escape outside
    registration.set (some unregister)
    doc.toEventTarget.addEventListener (← js#"pointerdown") press true signal
    doc.toEventTarget.addEventListener (← js#"pointerup") release true signal
    doc.toEventTarget.addEventListener (← js#"pointercancel") release true signal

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
  dispose : Js.Function0 Unit
  origin : Element
  surface : Element
  update : Bool → DomM Unit → DomM Unit
  position : DomM Unit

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

private def attachFloating (signal : AbortSignal) (dispose : Js.Function0 Unit)
    (origin surface : Element) (style : CSSStyleDeclaration) (pointerOpened : Bool)
    (onLeave : DomM Unit) : DomM Floating := do
  let computed ← (← Window.current).getComputedStyle surface
  let maxWidth ← JsValue.toString (← computed.getPropertyValue (← js#"max-width"))
  let maxHeight ← JsValue.toString (← computed.getPropertyValue (← js#"max-height"))
  for name in #["position", "left", "top", "max-width", "max-height",
      "overflow-x", "overflow-y", "box-sizing"] do
    Browser.Internal.saveStyle signal style (← JsValue.ofString name)
  style.setProperty (← js#"position") (Js.Nullable.ofJs (← js#"fixed"))
  style.setProperty (← js#"box-sizing") (Js.Nullable.ofJs (← js#"border-box"))
  style.setProperty (← js#"max-width") (← limit maxWidth "calc(100vw - 16px)")
  style.setProperty (← js#"overflow") (Js.Nullable.ofJs (← js#"auto"))
  let position := place origin surface style maxHeight
  position
  origin.observeGeometry surface position signal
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
    let timer ← signal.delay? (do
      pending.set none
      if ← pressed.get then return
      unless ← occupied do (← leaveAction.get)) 140
    pending.set timer
  let enter ← Browser.Internal.guardedListener signal fun _ => cancel
  let leave ← Browser.Internal.guardedListener signal fun _ => schedule
  let down ← Browser.Internal.guardedListener signal fun _ => pressed.set true
  let up ← Browser.Internal.guardedListener signal fun event => do
    if ← pressed.get then
      pressed.set false
      cancel
      if let some target ← event.targetOption then
        if ← DOMNode.contains surface target then return
      unless ← hasSelection surface do schedule
  let window := (← Window.current).toEventTarget
  for target in #[origin.toEventTarget, surface.toEventTarget] do
    target.addEventListener (← js#"pointerenter") enter (signal := signal)
    target.addEventListener (← js#"pointerleave") leave (signal := signal)
  surface.toEventTarget.addEventListener (← js#"pointerdown") down true signal
  window.addEventListener (← js#"pointerup") up true signal
  window.addEventListener (← js#"pointercancel") up true signal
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
  return { dispose, origin, surface, update := refresh, position }

/-- Position a portal popup outside clipping ancestors. Follow scroll, viewport
and element size changes. Allow a short pointer crossing between the two regions.
Keep the popup open for keyboard focus and while dragging to select its text.
Set `pointerOpened` for pointer previews so a previously focused trigger
does not keep them open. When Suspense hides the owner, pending leave and
geometry tracking stop. Reveal reattaches to the current nodes if still
active. The caller owns the open state. -/
def useFloating (anchor popup : Ref (Js.Nullable Element)) (active : Bool)
    (onLeave : DomM Unit) (pointerOpened : Bool := false) : ReactM Unit := do
  -- Suspense disconnects layout effects on hide but leaves passive effects
  -- mounted. Cancel the old timer and geometry tracking in the layout phase.
  -- On reveal, React 19 replays the latest committed setup even with empty deps.
  let reconciled ← RuntimeRef.new false
  js#let (_owner, refresh) ← useState (← Js.Nullable.null (α := AbortSignal))
  let connect := fun (start : AbortSignal → DomM Unit) => do
    useBrowserLayoutEffect (deps := ← deps#[]) fun signal => do
      start signal
      -- This flag belongs to one render. If React replays its layout setup
      -- without rendering again, a memoized child needs a fresh passive pass.
      if ← reconciled.get then
        Js.Function.callVoid refresh (SetStateAction.ofValue (Js.Nullable.ofJs signal))
  useAttachment (α := Floating) connect fun parent slot => do
    reconciled.set active
    let origin := Js.Nullable.toOption (← Ref.get anchor)
    let surface := Js.Nullable.toOption (← Ref.get popup)
    if let some live ← slot.get then
      if let (true, some a, some b) := (active, origin, surface) then
        if (← Js.strictEqual a live.origin) && (← Js.strictEqual b live.surface) then
          live.update pointerOpened onLeave
          live.position
          return
      slot.set none
      Js.Function.call0Void live.dispose
    if let (true, some a, some b) := (active, origin, surface) then
      let some inlineStyle ← b.as? ElementCSSInlineStyle | return
      Browser.Internal.attach parent fun signal dispose => do
        let live ← attachFloating signal dispose a b (← inlineStyle.getStyle) pointerOpened onLeave
        slot.set (some live)

end Lean.Vir.React.Hooks
