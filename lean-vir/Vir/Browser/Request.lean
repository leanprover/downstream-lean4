/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Browser.Types

public section

namespace Lean.Vir.Browser

/-! The types of the `RequestInit` properties `method` and `body`. -/

/-- The method of a request: `.post`, or a `Js.String` for any other verb, such as
`js#"PROPFIND"`. A value is the JavaScript string, and `toJs` gives it as a `Js.String`. -/
@[vir_js_interface]
structure RequestMethod extends toJs : Js.String where
  private mk ::

@[inline] def RequestMethod.unsafeFromHandle (handle : JsHandle) : RequestMethod :=
  ⟨Js.String.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView RequestMethod where
  toHandle value := value.handle
  unsafeFromHandle := RequestMethod.unsafeFromHandle

@[inline] instance : CoeOut RequestMethod Js.String := ⟨RequestMethod.toJs⟩
@[inline] instance : Coe Js.String RequestMethod := ⟨JsHandleView.unsafeCast⟩
instance : Js.Extends RequestMethod Js.String := .unsafeIntro

@[inline] def RequestMethod.get : RequestMethod := JsHandleView.unsafeCast (JsValue.Internal.literal "GET")
@[inline] def RequestMethod.head : RequestMethod := JsHandleView.unsafeCast (JsValue.Internal.literal "HEAD")
@[inline] def RequestMethod.post : RequestMethod := JsHandleView.unsafeCast (JsValue.Internal.literal "POST")
@[inline] def RequestMethod.put : RequestMethod := JsHandleView.unsafeCast (JsValue.Internal.literal "PUT")
@[inline] def RequestMethod.delete : RequestMethod := JsHandleView.unsafeCast (JsValue.Internal.literal "DELETE")
@[inline] def RequestMethod.patch : RequestMethod := JsHandleView.unsafeCast (JsValue.Internal.literal "PATCH")
@[inline] def RequestMethod.options : RequestMethod := JsHandleView.unsafeCast (JsValue.Internal.literal "OPTIONS")

/--
The body of a request, as TypeScript's `BodyInit`: a `Js.String`, `FormData`,
`URLSearchParams`, a `Blob`, a `Js.ArrayBuffer`, or a view of one, such as
`Js.Uint8Array`. Convert Lean text with `← text.toJs` and Lean bytes with
`← Js.Uint8Array.ofBytes bytes`. A `ReadableStream` has no Lean view yet.
-/
structure BodyInit where
  private mk ::
  toJs : Js.Any

@[inline] def BodyInit.ofString (body : Js.String) : BodyInit := ⟨Js.erase body⟩
@[inline] def BodyInit.ofFormData (body : FormData) : BodyInit := ⟨Js.erase body⟩
@[inline] def BodyInit.ofURLSearchParams (body : URLSearchParams) : BodyInit := ⟨Js.erase body⟩
@[inline] def BodyInit.ofBlob (body : Blob) : BodyInit := ⟨Js.erase body⟩
@[inline] def BodyInit.ofArrayBuffer (body : Js.ArrayBuffer) : BodyInit := ⟨Js.erase body⟩
@[inline] def BodyInit.ofArrayBufferView (body : Js.ArrayBufferView) : BodyInit := ⟨Js.erase body⟩

@[inline] instance : Coe Js.String BodyInit := ⟨BodyInit.ofString⟩
@[inline] instance : Coe FormData BodyInit := ⟨BodyInit.ofFormData⟩
@[inline] instance : Coe URLSearchParams BodyInit := ⟨BodyInit.ofURLSearchParams⟩
@[inline] instance : Coe Blob BodyInit := ⟨BodyInit.ofBlob⟩
@[inline] instance : Coe Js.ArrayBuffer BodyInit := ⟨BodyInit.ofArrayBuffer⟩
@[inline] instance : Coe Js.ArrayBufferView BodyInit := ⟨BodyInit.ofArrayBufferView⟩

@[no_expose] instance : Js.Property BodyInit Js.Any := ⟨fun body => pure body.toJs, fun body => pure ⟨body⟩⟩

end Lean.Vir.Browser
