/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. -/
module

public import Vir.ProofWidgets.Jsx
public import Vir.React
public meta import Vir.Attributes

public section

namespace Vir.Fixtures.ReactPortalPrefix

open Lean.Vir Lean.Vir.Browser Lean.Vir.React

open scoped Lean.Vir.Js

/-- Read the React key and native repeat policy during the same dispatch. -/
@[vir_export] def normalizedKey (event : SyntheticEvent) : DomM (Js.UndefinedOr Js.String) := do
  let native ← event.nativeEventInDom
  let some keyboard ← KeyboardEvent.fromEvent native | Js.UndefinedOr.undefined
  if ← keyboard.getRepeat then return ← Js.UndefinedOr.undefined
  SyntheticEvent.getKey event

@[vir_export] def component (value : Js.Any) : ReactM (Js.Nullable ElementType) := do
  Js.Nullable.ofOption (← ElementType.fromComponent? value)

/-- Called from a native component. The component owns the refs and open state. -/
@[vir_export] def useInteractions
    (group anchor popup : Ref (Js.Nullable Browser.Element))
    (pressState : Ref (Js Bool)) (active : Bool) (close : Js.Function0 Unit) : ReactM Unit := do
  let dismiss : Browser.DomM Unit := Js.Function.call0Void close
  Hooks.useRovingFocus group (← js#":scope > [data-item]")
  Hooks.useDismiss anchor popup active dismiss (pressState := some pressState)
  Hooks.useFloating anchor popup active dismiss

@[vir_export] def usePortalInteractions
    (anchor popup : Ref (Js.Nullable Browser.Element))
    (pressState : Ref (Js Bool)) (active pointerOpened consumeEscape : Bool)
    (close : Js.Function0 Unit) : ReactM Unit := do
  let dismiss : Browser.DomM Unit := Js.Function.call0Void close
  Hooks.useDismiss anchor popup active dismiss (consumeEscape := consumeEscape)
    (pressState := some pressState)
  Hooks.useFloating anchor popup active dismiss (pointerOpened := pointerOpened)

@[vir_export] def mount (container portalTarget : Element) (identifierPrefix : Js.String) :
    DomM Root := do
  let root ← Root.createWithPrefix container identifierPrefix
  let node ← ReactM.run do
    let view ← FunctionComponent.ofLean fun (_ : Js.Object) => do
      let id ← Hooks.useId
      let group ← Hooks.useRef (← Js.Nullable.null (α := Element))
      let anchor ← Hooks.useRef (← Js.Nullable.null (α := Element))
      let popup ← Hooks.useRef (← Js.Nullable.null (α := Element))
      let pressState ← Hooks.useRef (← JsValue.ofBool false)
      useInteractions group anchor popup pressState true (← Js.Function.ofLean0Void (pure ()))
      let child ← jsx%{<span ref={popup} className="portal-child">{pure id}</span>}
      let portal ← React.createPortal child portalTarget
      jsx%{<section ref={group} id={id}>
        <span ref={anchor} data-item="trigger">{pure id}</span>{pure portal}
      </section>}
    Node.functionComponent view (← Js.Object.empty) (← Js.Array.empty (α := Node))
  root.render node
  return root

@[vir_export] def unmount (root : Root) : DomM Unit :=
  root.unmount

structure Item where
  label : String
  count : Nat
  deriving Js.FromJsonSafe

@[vir_export] def decodeArray (value : Js.Any) : RuntimeM (Except String (Array Item)) :=
  Js.decode? value

@[vir_export] def decodeList (value : Js.Any) : RuntimeM (Except String (List Item)) :=
  Js.decode? value

@[vir_export] def decodeNested (value : Js.Any) : RuntimeM (Except String (Array (Array Item))) :=
  Js.decode? value

end Vir.Fixtures.ReactPortalPrefix
