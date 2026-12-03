/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

meta import Vir.Attributes
public import Vir.Browser
public import fixtures.FormatPretty

open Lean.Vir Lean.Vir.Browser

@[vir_js "test.resources.hostLabel"]
public opaque Vir.Resources.Test.hostLabel : RuntimeM (Js String)

@[vir_export]
public def Vir.Resources.Test.readHostLabel : RuntimeM (Js String) :=
  Vir.Resources.Test.hostLabel

@[vir_export]
public def Vir.Resources.Test.readDocument : DomM (Js Document) :=
  Document.current

@[vir_export]
public def Vir.Resources.Test.prettyScore : Nat :=
  Vir.Fixtures.FormatPretty.formatPrettyScore

@[vir_export]
public def Vir.Resources.Test.leanError : IO Unit :=
  throw (IO.userError "resource recoverable error")

-- Startup markers remain callable exports, not an automatic creation action.
@[vir_startup]
public def Vir.Resources.Test.manualStartup : IO Unit :=
  throw (IO.userError "startup requires an explicit call")

namespace Vir.Resources.Test

@[vir_export]
public def inspectLayout (element : @& Js Element) : DomM (Js.Array Float) := do
  let window ← Window.current
  let rect ← Element.getBoundingClientRect element
  Js.Array.ofArray #[
    ← DOMRect.getLeft rect, ← DOMRect.getTop rect, ← DOMRect.getRight rect, ← DOMRect.getBottom rect,
    ← DOMRect.getWidth rect, ← DOMRect.getHeight rect, ← DOMRect.getX rect, ← DOMRect.getY rect,
    ← Window.getInnerWidth window, ← Window.getInnerHeight window,
    ← Window.getScrollX window, ← Window.getScrollY window
  ]

@[vir_export]
public def inspectDOM (parent : @& Js HTMLElement) (child : @& Js HTMLElement) :
    DomM (Js.Array Js.Any.Value) := do
  let doc ← Document.current
  let element := HTMLElement.toElement parent
  let childElement := HTMLElement.toElement child
  let id ← JsValue.ofString "vir-priority-child"
  let className ← JsValue.ofString "vir-priority-parent"
  let selector ← JsValue.ofString ".vir-priority-parent"
  let marker ← JsValue.ofString "data-marker"
  let color ← JsValue.ofString "color"
  let tokens ← Element.getClassList element
  let style ← Window.getComputedStyle (← Window.current) element
  let inlineStyle ← ElementCSSInlineStyle.fromElementNullable element
  let removed ← match ← Js.Nullable.toOption inlineStyle with
    | some value => CSSStyleDeclaration.removeProperty (← ElementCSSInlineStyle.getStyle value) color
    | none => JsValue.ofString ""
  let matched ← Element.matchesSelector element selector
  let closest ← Element.closest childElement selector
  let contains ← Element.contains element (← Js.Nullable.ofJs (Element.toNode childElement))
  let clone ← Element.cloneNode element (← JsValue.ofBool true)
  let found ← Document.getElementById doc id
  let hadAttribute ← Element.hasAttribute element marker
  Element.removeAttribute element marker
  HTMLElement.focus child
  let focused ← Document.getActiveElement doc
  HTMLElement.blur child
  let blurred ← Document.getActiveElement doc
  HTMLElement.setHidden parent (← HiddenState.untilFound)
  let hidden ← HTMLElement.getHidden parent
  HTMLElement.setHidden parent (HiddenState.ofBool (← JsValue.ofBool false))
  let hostHash ← Location.getHash (← Window.getLocation (← Window.current))
  Js.Array.ofArray #[
    Js.erase (← Document.getBody doc), Js.erase (← Document.getDocumentElement doc),
    Js.erase found, Js.erase focused, Js.erase blurred,
    Js.erase matched, Js.erase closest, Js.erase contains, Js.erase clone,
    Js.erase (← Element.getParentElement childElement), Js.erase (← DOMTokenList.contains tokens className),
    Js.erase (← CSSStyleDeclaration.getPropertyValue style color), Js.erase removed,
    Js.erase hadAttribute, Js.erase (← Element.hasAttribute element marker),
    Js.erase hidden, Js.erase (← HTMLElement.getDataset parent), Js.erase hostHash,
    Js.erase (← HTMLElement.fromElementNullable element)
  ]

@[vir_export]
public def replaceContent (element : @& Js Element) (child : @& Js Element) : DomM Unit :=
  do
    let text ← JsValue.ofString "VIR"
    Element.replaceChildren element (← Js.Array.ofArray #[
      NodeOrText.ofString text, NodeOrText.ofNode (Element.toNode child)])

@[vir_export]
public def addPriorityListeners (listener : @& Js EventListener) : DomM Unit := do
  let event ← JsValue.ofString "vir-priority"
  Window.addEventListener (← Window.current) event listener
  Document.addEventListener (← Document.current) event listener

@[vir_export]
public def removePriorityListeners (listener : @& Js EventListener) : DomM Unit := do
  let event ← JsValue.ofString "vir-priority"
  Window.removeEventListener (← Window.current) event listener
  Document.removeEventListener (← Document.current) event listener

@[vir_export]
public def observePrioritySize (element : @& Js Element) (notify : @& Js ResizeObserverCallback) :
    DomM (Js ResizeObserver) := do
  let observer ← ResizeObserver.create (← Js.Function.ofLean2Void fun entries observer =>
    Js.Function.call2Void notify entries observer)
  ResizeObserver.observe observer element
  pure observer

@[vir_export]
public def disconnectPrioritySize (observer : @& Js ResizeObserver) : DomM Unit :=
  ResizeObserver.disconnect observer

@[vir_export]
public def inspectURL (relative base : @& Js String) : DomM (Js.Array String) := do
  let url ← URL.create relative base
  Js.Array.ofArray #[← URL.getHref url, ← URL.getPathname url, ← URL.getSearch url, ← URL.getHash url]

@[vir_export]
public def fetchPriority (url : @& Js String) (init : @& Js.UndefinedOr Js.Object.Value) :
    DomM (Js.Promise Response) :=
  Fetch.fetch url init

@[vir_export]
public def inspectResponse (response : @& Js Response) : DomM (Js.Array Js.Any.Value) := do
  Js.Array.ofArray #[Js.erase (← Response.getOk response), Js.erase (← Response.getStatus response)]

@[vir_export]
public def textResponse (response : @& Js Response) : DomM (Js.Promise String) :=
  Response.text response

@[vir_export]
public def jsonResponse (response : @& Js Response) : DomM (Js.Promise Js.Any.Value) :=
  Response.json response

end Vir.Resources.Test
