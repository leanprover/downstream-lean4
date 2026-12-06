/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js
public import Vir.Runtime

public section

namespace Lean.Vir.Browser

/-- Browser/DOM effect used by Lean-authored browser code. -/
@[expose, irreducible] def DomM (α : Type) : Type :=
  Lean.Vir.RuntimeM α

namespace DomM

/-- Explicit identity conversion for a browser action used as a generic JS callback body. -/
@[inline] def toRuntime (action : DomM α) : Lean.Vir.RuntimeM α := by
  unfold DomM at action
  exact action

/-- Runs a browser/DOM action at an exported `IO` boundary. -/
def run (action : DomM α) : IO α :=
  by
    unfold DomM at action
    exact action.run

instance : Monad DomM where
  pure value :=
    by
      unfold DomM
      exact pure value
  bind action next :=
    by
      unfold DomM at action
      unfold DomM
      exact action >>= fun value => by
        unfold DomM at next
        exact next value

instance : MonadLift Lean.Vir.RuntimeM DomM where
  monadLift action :=
    by
      unfold DomM
      exact action

instance : MonadExceptOf IO.Error DomM := by
  unfold DomM
  infer_instance

instance : MonadFinally DomM := by
  unfold DomM
  infer_instance

instance : Nonempty (DomM α) :=
  by
    unfold DomM
    infer_instance

end DomM

/-- Exact JavaScript `Console` receiver. -/
opaque Console : Type

/-- Exact browser `Document` receiver. -/
opaque Document : Type

/--
Browser DOM element object class.

Lean code receives element values from `Document.querySelector` and passes them
to `Element` or more-specific element APIs. The current `wasm32-wasip1` runtime
represents this as a typed JavaScript object resource; Lean programs should not
construct or persist assumptions about the resource representation.

Reference: [MDN `Element`](https://developer.mozilla.org/en-US/docs/Web/API/Element).
-/
opaque Element : Type

/-- Exact DOM node, including nodes that are not elements. -/
opaque DOMNode : Type

/-- Exact HTML element, including its HTML-specific focus and reflection APIs. -/
opaque HTMLElement : Type

/-- Exact native `Node | string` value for child replacement. -/
opaque NodeOrText : Type

/-- Exact browser `DOMRect` returned by layout calculations. -/
opaque DOMRect : Type

/-- Exact browser `DOMStringMap` returned by `HTMLElement.dataset`. -/
opaque DOMStringMap : Type

/-- Exact native `HTMLElement.hidden` value, including the `"until-found"` state. -/
opaque HiddenState : Type

/-- Exact native JavaScript `PointerEvent`. -/
opaque PointerEvent : Type

/-- Exact native JavaScript `WheelEvent`. -/
opaque WheelEvent : Type

/-- Exact current browser window. -/
opaque Window : Type

/-- Exact browser location associated with a window. -/
opaque Location : Type

/-- Native resize observer. The caller owns its observation lifetime. -/
opaque ResizeObserver : Type

/-- Exact notification entry passed to a native resize observer. -/
opaque ResizeObserverEntry : Type

/-- The native callback receives both the native entries array and the same observer. -/
abbrev ResizeObserverCallback : Type :=
  Lean.Vir.Js.Function.Binary (Lean.Vir.Js.Array ResizeObserverEntry)
    (Lean.Vir.Js ResizeObserver) Unit

/-- Exact JavaScript `URL` object. -/
opaque URL : Type

/-- Exact native Fetch response, with the browser's body and consumption state. -/
opaque Response : Type

/-- Views an HTML element as a DOM element, preserving its identity. -/
@[inline] def HTMLElement.toElement (element : Lean.Vir.Js HTMLElement) : Lean.Vir.Js Element := by
  unfold Lean.Vir.Js at *
  exact element

/-- Views a DOM element as a node, preserving its identity. -/
@[inline] def Element.toNode (element : Lean.Vir.Js Element) : Lean.Vir.Js DOMNode := by
  unfold Lean.Vir.Js at *
  exact element

/-- Selects the node arm of a native child replacement argument. -/
@[inline] def NodeOrText.ofNode (node : Lean.Vir.Js DOMNode) : Lean.Vir.Js NodeOrText := by
  unfold Lean.Vir.Js at *
  exact node

/-- Selects the string arm of a native child replacement argument. -/
@[inline] def NodeOrText.ofString (text : Lean.Vir.Js String) : Lean.Vir.Js NodeOrText := by
  unfold Lean.Vir.Js at *
  exact text

/-- Reads or writes dataset properties through the existing JavaScript object API. -/
@[inline] def DOMStringMap.toObject (map : Lean.Vir.Js DOMStringMap) : Lean.Vir.Js.Object := by
  unfold Lean.Vir.Js.Object Lean.Vir.Js at *
  exact map

/-- Selects the boolean arm of the native hidden state. -/
@[inline] def HiddenState.ofBool (value : Lean.Vir.Js Bool) : Lean.Vir.Js HiddenState := by
  unfold Lean.Vir.Js at *
  exact value

/-- Selects the native hidden-until-found state. -/
def HiddenState.untilFound : DomM (Lean.Vir.Js HiddenState) := do
  let value ← Lean.Vir.JsValue.ofString "until-found"
  return by
    unfold Lean.Vir.Js at *
    exact value

/-- Exact browser `DOMTokenList` value returned by `Element.classList`. -/
opaque DOMTokenList : Type

/-- Exact element value implementing the browser `ElementCSSInlineStyle` interface. -/
opaque ElementCSSInlineStyle : Type

/-- Exact browser `CSSStyleDeclaration` value returned by `ElementCSSInlineStyle.style`. -/
opaque CSSStyleDeclaration : Type

/-- Exact browser `Event` value; its practical validity follows browser semantics. -/
opaque Event : Type

/-- Exact browser `EventTarget` value returned by event properties. -/
opaque EventTarget : Type

/-- Exact native abort controller; cancellation remains caller-managed. -/
opaque AbortController : Type

/-- Exact native signal returned by an abort controller. -/
opaque AbortSignal : Type

/-- Exact browser `KeyboardEvent`; VIR adds no callback-local wrapper or lifetime restriction. -/
opaque KeyboardEvent : Type

/-- Exact JavaScript function value accepted by the DOM event-listener APIs. -/
abbrev EventListener : Type :=
  Lean.Vir.Js.Function.Unary (Lean.Vir.Js Event) Unit

/-- Browser `HTMLInputElement` object class. -/
opaque HTMLInputElement : Type

/-- Browser `HTMLCanvasElement` object class. -/
opaque HTMLCanvasElement : Type

/-- Browser two-dimensional canvas rendering context. -/
opaque CanvasRenderingContext2D : Type

/-- Exact native JavaScript `CanvasGradient`. -/
opaque CanvasGradient : Type

/-- Exact native JavaScript `CanvasImageSource`. -/
opaque CanvasImageSource : Type

/-- Exact native JavaScript `Path2D`. -/
opaque Path2D : Type

/-- Exact native JavaScript `ImageData`. -/
opaque ImageData : Type

/-- Exact native JavaScript `SVGElement`. -/
opaque SVGElement : Type

/-- Exact native JavaScript `SVGSVGElement`. -/
opaque SVGSVGElement : Type

/-- Exact native JavaScript `SVGGraphicsElement`. -/
opaque SVGGraphicsElement : Type

/-- Exact native JavaScript `SVGAnimatedRect`. -/
opaque SVGAnimatedRect : Type

/-- Native SVG geometry with x, y, width and height. An animated rectangle's base value stays live. -/
opaque SVGRect : Type

/-- Browser-owned dimensions returned by `CanvasRenderingContext2D.measureText`. -/
opaque TextMetrics : Type

/--
JavaScript-owned canvas fill/stroke style value.

This faithfully represents the string, `CanvasGradient`, and `CanvasPattern`
arms of the browser union without choosing a Lean-side conversion policy.
-/
opaque CanvasStyle : Type

/-- Widens the phantom shape of the same native CanvasGradient. -/
@[inline] def CanvasGradient.toStyle (value : Lean.Vir.Js CanvasGradient) : Lean.Vir.Js CanvasStyle := by
  unfold Lean.Vir.Js at *
  exact value

/-- Widens the phantom shape of the same native HTMLCanvasElement. -/
@[inline] def HTMLCanvasElement.toImageSource (value : Lean.Vir.Js HTMLCanvasElement) : Lean.Vir.Js CanvasImageSource := by
  unfold Lean.Vir.Js at *
  exact value

/-- Widens the phantom shape of the same native SVGElement. -/
@[inline] def SVGElement.toElement (value : Lean.Vir.Js SVGElement) : Lean.Vir.Js Element := by
  unfold Lean.Vir.Js at *
  exact value

/-- Widens the phantom shape of the same native SVGSVGElement. -/
@[inline] def SVGSVGElement.toSVGElement (value : Lean.Vir.Js SVGSVGElement) : Lean.Vir.Js SVGElement := by
  unfold Lean.Vir.Js at *
  exact value

/-- Widens the phantom shape of the same native SVGGraphicsElement. -/
@[inline] def SVGGraphicsElement.toSVGElement (value : Lean.Vir.Js SVGGraphicsElement) : Lean.Vir.Js SVGElement := by
  unfold Lean.Vir.Js at *
  exact value

/-- Exact native JavaScript `WebGL2RenderingContext`. -/
opaque WebGL2RenderingContext : Type

/-- Exact native JavaScript `WebGLShader`. -/
opaque WebGLShader : Type

/-- Exact native JavaScript `WebGLProgram`. -/
opaque WebGLProgram : Type

/-- Exact native JavaScript `WebGLBuffer`. -/
opaque WebGLBuffer : Type

/-- Exact native JavaScript `WebGLVertexArrayObject`. -/
opaque WebGLVertexArrayObject : Type

/-- Exact native JavaScript `WebGLUniformLocation`. -/
opaque WebGLUniformLocation : Type

/-- Browser timeout registration resource. -/
opaque Timeout : Type

/-- Browser interval registration resource. -/
opaque Interval : Type

/-- Browser animation-frame registration resource. -/
opaque AnimationFrame : Type

end Lean.Vir.Browser
