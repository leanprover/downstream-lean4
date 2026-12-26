/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Browser.Generated

public section

namespace Lean.Vir.Browser

/-! `fetch` with named, checked options. `RequestTarget`, `BlobPart`, and
`BodyInit` stand for TypeScript unions, with one coercion per accepted type.
The coercions only wrap a JavaScript value. Copying Lean text, bytes, or arrays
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

/-- HTTP method for `fetch`. Custom verbs use `Fetch.fetchWithInit`. -/
inductive RequestMethod where
  | get | head | post | put | delete | patch | options
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The string JavaScript uses for this method. -/
def RequestMethod.toString : RequestMethod → String
  | .get => "GET"
  | .head => "HEAD"
  | .post => "POST"
  | .put => "PUT"
  | .delete => "DELETE"
  | .patch => "PATCH"
  | .options => "OPTIONS"

instance : ToString RequestMethod := ⟨RequestMethod.toString⟩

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

/-- Creates a `Blob` from native JavaScript parts, such as
`Blob.create (← js#[text])` or `let parts : Js.Array BlobPart ← js#[text, blob]; Blob.create parts`. -/
def Blob.create {α : Type} [BlobPart.Item α]
    (parts : Js.Array α) (type : Option Js.String := none) : DomM Blob := do
  let options ← match type with
    | none => Js.UndefinedOr.undefined
    | some type => do
      let obj ← Js.Object.empty
      obj.set (← JsValue.ofString "type") type
      pure (Js.UndefinedOr.ofJs obj)
  Internal.createBlob (JsHandleView.unsafeCast parts) options

open scoped Lean.Vir.Js in
/-- Creates a `Blob` with the text in UTF-8, such as
`Blob.ofString text (type := ← js#"text/csv")`. -/
def Blob.ofString (text : String) (type : Option Js.String := none) : DomM Blob := do
  let part ← text.toJs
  Blob.create (← js#[part]) type

open scoped Lean.Vir.Js in
/-- Creates a `Blob` with a copy of the bytes. -/
def Blob.ofBytes (bytes : ByteArray) (type : Option Js.String := none) : DomM Blob := do
  let part ← Js.Uint8Array.ofBytes bytes
  Blob.create (← js#[part]) type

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

/--
Calls `fetch(url, init)` with a JavaScript options object, such as one from
JavaScript code. Lean does not check its options:

```
let init ← js%{"method" := js#"POST", "body" := ← text.toJs}
let response ← Fetch.fetchWithInit (← js#"/api/items") init
```
-/
@[inline] def Fetch.fetchWithInit (url : RequestTarget) (init : Js.Object) :
    DomM (Js.Promise Response) := do
  Internal.fetch url.toJs init

/--
Requests a resource, as `fetch(url, { ... })` does in JavaScript:

```
let response ← fetch (← js#"/api/items") (method := .post) (body := ← text.toJs)
  (signal := signal)
```

The promise resolves for any HTTP status, so check `response.getOk`. It rejects
with a `TypeError` for a network error or an invalid request. If the signal
aborts, it rejects with the signal's reason, by default an `AbortError`
`DOMException`. An empty `referrer` sends none. VIR forwards supplied optional
values (`headers`, `body`, `signal`, `integrity`, `referrer`) and enum or flag
options that differ from the browser defaults. For custom HTTP methods or
options that are missing here, use `Fetch.fetchWithInit`.
-/
def fetch (url : RequestTarget) (method : RequestMethod := .get)
    (headers : Option Headers := none)
    (body : Option BodyInit := none) (signal : Option AbortSignal := none)
    (credentials : RequestCredentials := .sameOrigin) (mode : RequestMode := .cors)
    (cache : RequestCache := .default) (redirect : RequestRedirect := .follow)
    (priority : RequestPriority := .auto) (keepalive : Bool := false)
    (integrity : Option Js.String := none) (referrer : Option Js.String := none)
    (referrerPolicy : ReferrerPolicy := .empty) :
    DomM (Js.Promise Response) := do
  let init ← Js.Object.empty
  let set {α} [JsHandleView α] (name : String) (value : α) : RuntimeM Unit := do
    init.set (← JsValue.ofString name) value
  let setChoice {α} [BEq α] (name : String) (value default : α) (toStr : α → String) :
      RuntimeM Unit := do
    if value != default then set name (← JsValue.ofString (toStr value))
  setChoice "method" method .get RequestMethod.toString
  if let some headers := headers then set "headers" headers
  if let some body := body then set "body" body.toJs
  if let some signal := signal then set "signal" signal
  setChoice "credentials" credentials .sameOrigin RequestCredentials.toString
  setChoice "mode" mode .cors RequestMode.toString
  setChoice "cache" cache .default RequestCache.toString
  setChoice "redirect" redirect .follow RequestRedirect.toString
  setChoice "priority" priority .auto RequestPriority.toString
  if keepalive then set "keepalive" (← JsValue.ofBool true)
  if let some integrity := integrity then set "integrity" integrity
  if let some referrer := referrer then set "referrer" referrer
  setChoice "referrerPolicy" referrerPolicy .empty ReferrerPolicy.toString
  Internal.fetch url.toJs init

end Lean.Vir.Browser
