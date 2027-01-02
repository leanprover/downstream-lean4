/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Browser.Generated

public section

namespace Lean.Vir.Browser

/-! `fetch` with checked options. `RequestTarget`, `BlobPart`, and `BodyInit` stand
for TypeScript unions, with one coercion per accepted type. The coercions only wrap a JavaScript value. Copying Lean text, bytes, or arrays
takes time, so ordinary constructors (`Headers.create`, `URLSearchParams.create`,
`FormData.create`, `Blob.create`, `fetch`) stay close to native JavaScript, and
helpers that copy Lean data state the conversion in their name (`Blob.ofString`,
`Blob.ofBytes`). -/

/-- The URL of a request: a `Js.String` or a `URL`. -/
structure RequestTarget where
  private mk ::
  toJs : Js.Any

@[inline] def RequestTarget.ofString (url : Js.String) : RequestTarget := ⟨Js.erase url⟩
@[inline] def RequestTarget.ofURL (url : URL) : RequestTarget := ⟨Js.erase url⟩

@[inline] instance : Coe Js.String RequestTarget := ⟨RequestTarget.ofString⟩
@[inline] instance : Coe URL RequestTarget := ⟨RequestTarget.ofURL⟩

/-- One part of a `Blob`, as TypeScript's `BlobPart`: a `Js.String`, a `Blob`,
a `Js.ArrayBuffer`, or a view of one, such as `Js.Uint8Array`. -/
structure BlobPart where
  private mk ::
  toJs : Js.Any

@[inline] def BlobPart.unsafeFromHandle (handle : JsHandle) : BlobPart :=
  ⟨JsHandleView.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView BlobPart where
  toHandle part := JsHandleView.toHandle part.toJs
  unsafeFromHandle := BlobPart.unsafeFromHandle

@[inline] def BlobPart.ofString (part : Js.String) : BlobPart := ⟨Js.erase part⟩
@[inline] def BlobPart.ofBlob (part : Blob) : BlobPart := ⟨Js.erase part⟩
@[inline] def BlobPart.ofArrayBuffer (part : Js.ArrayBuffer) : BlobPart := ⟨Js.erase part⟩
@[inline] def BlobPart.ofArrayBufferView (part : Js.ArrayBufferView) : BlobPart := ⟨Js.erase part⟩

@[inline] instance : Coe Js.String BlobPart := ⟨BlobPart.ofString⟩
@[inline] instance : Coe Blob BlobPart := ⟨BlobPart.ofBlob⟩
@[inline] instance : Coe Js.ArrayBuffer BlobPart := ⟨BlobPart.ofArrayBuffer⟩
@[inline] instance : Coe Js.ArrayBufferView BlobPart := ⟨BlobPart.ofArrayBufferView⟩

/-- Evidence that a value of type `α` is a `BlobPart`, so `Blob.create` can read
a `Js.Array α` without copying or changing its element type. -/
class BlobPart.Item (_α : Type) : Prop where
  private mk ::

instance : BlobPart.Item Js.String := ⟨⟩
instance : BlobPart.Item Blob := ⟨⟩
instance : BlobPart.Item Js.ArrayBuffer := ⟨⟩
instance : BlobPart.Item Js.ArrayBufferView := ⟨⟩
instance [Js.Extends α parent] [BlobPart.Item parent] : BlobPart.Item α := ⟨⟩
@[default_instance 0] instance : BlobPart.Item BlobPart := ⟨⟩

open scoped Lean.Vir.Js in
/-- Creates a `Blob` from native JavaScript parts, such as
`Blob.create (← js#[text])` or `let parts : Js.Array BlobPart ← js#[text, blob]; Blob.create parts`. -/
def Blob.create {α : Type} [BlobPart.Item α]
    (parts : Js.Array α) (type : Option Js.String := none) : DomM Blob := do
  let options : Js.Object ← js%{ type := type }
  Internal.createBlob (JsHandleView.unsafeCast parts) (.ofJs options)

open scoped Lean.Vir.Js in
/-- Creates a `Blob` with the text in UTF-8, such as
`Blob.ofString text (type := js#"text/csv")`. -/
def Blob.ofString (text : String) (type : Option Js.String := none) : DomM Blob := do
  let part ← text.toJs
  Blob.create (← js#[part]) type

open scoped Lean.Vir.Js in
/-- Creates a `Blob` with a copy of the bytes. -/
def Blob.ofBytes (bytes : ByteArray) (type : Option Js.String := none) : DomM Blob := do
  let part ← Js.Uint8Array.ofBytes bytes
  Blob.create (← js#[part]) type

/--
Requests a resource, as `fetch(url, { ... })` does in JavaScript:

```
let response ← fetch js#"/api/items" (← js%{ method := .post, body := ← text.toJs, signal })
```

The promise resolves for any HTTP status, so check `response.getOk`. It rejects
with a `TypeError` for a network error or an invalid request. If the signal
aborts, it rejects with the signal's reason, by default an `AbortError`
`DOMException`. An empty `referrer` sends none. For an option that `RequestInit`
does not have, declare your own type with `js_object MyInit extends RequestInit where ...`.
-/
def fetch (url : RequestTarget) (init : Option RequestInit := none) :
    DomM (Js.Promise Response) := do
  Internal.fetch url.toJs (← Js.UndefinedOr.ofOption init)

end Lean.Vir.Browser
