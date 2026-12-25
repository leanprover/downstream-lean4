/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Browser.Generated

public section

namespace Lean.Vir.Browser

/-! `fetch` with named, checked options. Each argument type below stands for a
TypeScript union. It has one coercion per accepted type and converts the value
when the request is made. -/

/-- The URL of a request: a `String`, a `Js.String` or a `URL`. -/
structure RequestTarget where
  toJs : RuntimeM Js.Any

@[inline] instance : Coe String RequestTarget := ⟨fun url => ⟨return Js.erase (← JsValue.ofString url)⟩⟩
@[inline] instance : Coe Js.String RequestTarget := ⟨fun url => ⟨pure (Js.erase url)⟩⟩
@[inline] instance : Coe URL RequestTarget := ⟨fun url => ⟨pure (Js.erase url)⟩⟩

/-- Name and value pairs as native arrays, for `Headers` and `URLSearchParams`. -/
def Internal.pairs (entries : Array (String × String)) : RuntimeM (Js.Array (Js.Array Js.String)) := do
  Js.Array.ofArray (← entries.mapM fun (name, value) => do
    Js.Array.ofArray #[← JsValue.ofString name, ← JsValue.ofString value])

/-- Creates `Headers` from name and value pairs. A repeated name keeps every
value. Throws a `TypeError` for an invalid name or value. -/
@[inline] def Headers.create (entries : Array (String × String) := #[]) : DomM Headers := do
  Internal.createHeaders (← Internal.pairs entries)

/-- Creates `URLSearchParams` from name and value pairs. Values are encoded when
the parameters are sent or converted with `toString`. -/
@[inline] def URLSearchParams.create (entries : Array (String × String) := #[]) :
    DomM URLSearchParams := do
  Internal.createURLSearchParams (← Internal.pairs entries)

private def createBlob (part : Js.Any) (type : String) : DomM Blob := do
  let options ← Js.Object.empty
  options.set (← JsValue.ofString "type") (← JsValue.ofString type)
  Internal.createBlob (← Js.Array.ofArray #[part]) options

/-- Creates a `Blob` with the text in UTF-8, such as `Blob.ofString text (type := "text/csv")`. -/
def Blob.ofString (text : String) (type : String := "") : DomM Blob := do
  createBlob (Js.erase (← JsValue.ofString text)) type

/-- Creates a `Blob` with a copy of the bytes. -/
def Blob.ofBytes (bytes : ByteArray) (type : String := "") : DomM Blob := do
  createBlob (Js.erase (← Js.Uint8Array.ofBytes bytes)) type

/--
The headers of a request, as TypeScript's `HeadersInit`: name and value pairs,
such as `#[("Accept", "application/json")]`, or `Headers`.
-/
structure HeadersInit where
  toJs : RuntimeM Js.Any

@[inline] instance : Coe (Array (String × String)) HeadersInit :=
  ⟨fun entries => ⟨return Js.erase (← Internal.pairs entries)⟩⟩
@[inline] instance : Coe (List (String × String)) HeadersInit :=
  ⟨fun entries => ⟨return Js.erase (← Internal.pairs entries.toArray)⟩⟩
@[inline] instance : Coe Headers HeadersInit := ⟨fun headers => ⟨pure (Js.erase headers)⟩⟩

/--
The body of a request, as TypeScript's `BodyInit`: a `String`, a `ByteArray`, a
`Js.String`, `FormData`, `URLSearchParams`, a `Blob`, a `Js.ArrayBuffer`, or a
view of one, such as `Js.Uint8Array`. A `ReadableStream` has no Lean view yet.
-/
structure BodyInit where
  toJs : RuntimeM Js.Any

@[inline] instance : Coe String BodyInit := ⟨fun text => ⟨return Js.erase (← JsValue.ofString text)⟩⟩
@[inline] instance : Coe ByteArray BodyInit := ⟨fun bytes => ⟨return Js.erase (← Js.Uint8Array.ofBytes bytes)⟩⟩
@[inline] instance : Coe Js.String BodyInit := ⟨fun body => ⟨pure (Js.erase body)⟩⟩
@[inline] instance : Coe FormData BodyInit := ⟨fun body => ⟨pure (Js.erase body)⟩⟩
@[inline] instance : Coe URLSearchParams BodyInit := ⟨fun body => ⟨pure (Js.erase body)⟩⟩
@[inline] instance : Coe Blob BodyInit := ⟨fun body => ⟨pure (Js.erase body)⟩⟩
@[inline] instance : Coe Js.ArrayBuffer BodyInit := ⟨fun body => ⟨pure (Js.erase body)⟩⟩
@[inline] instance : Coe Js.ArrayBufferView BodyInit := ⟨fun body => ⟨pure (Js.erase body)⟩⟩

/--
Calls `fetch(url, init)` with a JavaScript options object, such as one from
JavaScript code. Lean does not check its options:

```
let init ← js%{"method" := js#"POST", "body" := ← text.toJs}
let response ← Fetch.fetchWithInit "/api/items" init
```
-/
@[inline] def Fetch.fetchWithInit (url : RequestTarget) (init : Js.Object) :
    DomM (Js.Promise Response) := do
  Internal.fetch (← url.toJs) init

/--
Requests a resource, as `fetch(url, { ... })` does in JavaScript:

```
let response ← fetch "/api/items" (method := "POST") (body := text) (signal := signal)
```

The promise resolves for any HTTP status, so check `response.getOk`. It rejects
with a `TypeError` for a network error or an invalid request. If the signal
aborts, it rejects with the signal's reason, by default an `AbortError`
`DOMException`. An empty `referrer` sends none. VIR passes only the options that
differ from the defaults, which are the browser's own. For an option that is
missing here, use `Fetch.fetchWithInit`.
-/
def fetch (url : RequestTarget) (method : String := "GET") (headers : Option HeadersInit := none)
    (body : Option BodyInit := none) (signal : Option AbortSignal := none)
    (credentials : RequestCredentials := .sameOrigin) (mode : RequestMode := .cors)
    (cache : RequestCache := .default) (redirect : RequestRedirect := .follow)
    (priority : RequestPriority := .auto) (keepalive : Bool := false) (integrity : String := "")
    (referrer : String := "about:client") (referrerPolicy : ReferrerPolicy := .empty) :
    DomM (Js.Promise Response) := do
  let init ← Js.Object.empty
  let set {α} [JsHandleView α] (name : String) (value : α) : RuntimeM Unit := do
    init.set (← JsValue.ofString name) value
  let setString (name value default : String) : RuntimeM Unit := do
    if value != default then set name (← JsValue.ofString value)
  setString "method" method "GET"
  if let some headers := headers then set "headers" (← headers.toJs)
  if let some body := body then set "body" (← body.toJs)
  if let some signal := signal then set "signal" signal
  setString "credentials" credentials.toString "same-origin"
  setString "mode" mode.toString "cors"
  setString "cache" cache.toString "default"
  setString "redirect" redirect.toString "follow"
  setString "priority" priority.toString "auto"
  if keepalive then set "keepalive" (← JsValue.ofBool true)
  setString "integrity" integrity ""
  setString "referrer" referrer "about:client"
  setString "referrerPolicy" referrerPolicy.toString ""
  Internal.fetch (← url.toJs) init

end Lean.Vir.Browser
