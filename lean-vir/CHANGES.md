# unreleased
------------------------------

 - [runtime] The browser checks the HTTP type of the runtime module even
   when the inventory uses `application/javascript`. Serve the module as
   `text/javascript` or `application/javascript` and Wasm as
   `application/wasm` at a separate URL (#471).
 - [runtime] The browser and Node SDK now read host options once from own
   properties, including non-enumerable ones. If you inherited host options
   from a prototype, pass them directly on the options object instead (#469).
 - [js] Declare JavaScript object types with `js_object`, and create them with
   `js%{ title, delay := value, ...base }`. Names, types and missing properties
   are checked, and editors complete names. `js%{ }` now takes its type from its
   use: annotate a `let` with `Js.Object` where that is not known. Duplicate
   names are errors, also for JSX attributes. In JSX, component props declared
   with `js_object` replace `Js S` schemas: change `structure S` to `js_object S`,
   `Js S` to `S`, `js_field% props "title"` to `props.title`, and a field tagged
   `[js_optional]` to `title?`. Reading gives `Bool` and `Float` as Lean values, and
   an `Option` for an optional property. Object properties, JSX attributes
   and children take an `Option`, and `none` adds nothing. Attributes without a declared
   type also take `Bool` and `Float`. `js_field%` and `js_optional` are removed (#450).
 - [js] `js#"text"` is a plain `Js.String`, which Lean converts once and keeps.
   Remove the `←` before it: `fetch js#"/api"`. Where an action is expected, write
   `pure js#"text"`. Inside `js%{ }`, `js#[ ]`, `deps#[ ]` and JSX braces, `"text"` is
   Lean text: write `js#"text"` there too.
   Hosts with their own bindings need `js.string.literal`. Resource compatibility
   advances to 28, so rebuild existing packages (#450).
 - [runtime] The browser SDK keeps the document base selected for each
   package request and for the factory's deferred Wasm load. The SDK copies
   `URL` inputs. Compare a returned descriptor URL by `href` instead of object
   identity. With a custom `fetchBytes`, pass absolute URLs to keep requests
   stable across navigation (#472).
 - [browser] `fetch` and `scrollIntoView` take an options object, as in JavaScript.
   Change `fetch url (method := .post) (body := body)` to
   `fetch url (← js%{ method := .post, body })`, and
   `element.scrollIntoView (block := .nearest)` to
   `element.scrollIntoView (← js%{ block := .nearest })`. An option may be an `Option` value,
   and `none` leaves it out. JavaScript gets exactly the options you write.
   `Fetch.fetchWithInit` is removed: `RequestInit` takes any method, as in
   `method := js#"PROPFIND"`, and `js_object MyInit extends RequestInit` adds
   options. `element.focus` takes `preventScroll` and `focusVisible` (#450).
 - [browser] Choices such as `CanvasFillRule` and `InsertPosition` are JavaScript strings
   with a narrower type, as in TypeScript. `.evenodd` is unchanged, but `match`, `==` and
   `toString` are gone: compare with `← Js.strictEqual rule CanvasFillRule.evenodd`.
   `HiddenState.untilFound` needs no `←` (#450).
 - [lean] Use Lean 4.38.0-rc2 with the matching VIR SDK and browser runtime.
   Package format 14, runtime ABI 5 and interface manifest 17 stay unchanged.
 - [runtime] Support `UInt16.ofNatLT` and `USize.ofNat32`. Programs using
   these conversions need a Wasm runtime built with the new registrations.
 - [lean] The bindings no longer re-export the full `Lean` module or
   `Vir.Compiler.HostValidation`. Files using Lean compiler APIs or
   `Vir.Compiler.HostValidation` through a VIR import should import those
   modules directly (#446).
 - [browser] Narrow elements to `HTMLSelectElement` (`getValue`, `setValue`)
   and `HTMLOptionElement` (`getValue`, `getLabel`), with typed `"select"` and
   `"option"` element queries. Existing code with an explicit `Js.Nullable HTMLElement`
   or `Js.NodeList HTMLElement` annotation on `"select"`/`"option"` can pass
   `(as := HTMLElement)` or omit the annotation. Also aligns `browser.event.formValue`
   for cross-realm `<select>` and `<textarea>` elements (#441).
 - [infoview] Prepare the runtime RPC response at build time so each Lean
   worker can serve Wasm without encoding it again. Import `Vir.Resources.Runtime`
   explicitly for the full bundle or `Vir.Resources.Members` for bundle
   projections (#444).
 - [infoview] Generated widgets reuse the verified Wasm module across edits
   and reconnects when the embedded pack ID matches. Each program still gets
   its own runtime. Explicit file paths and unpinned requests still read
   their source (#449).
 - [infoview] Use `Lean.Vir.Infoview.embeddedWidget` to keep a custom panel
   mounted across program edits while reusing verified embedded Wasm. The
   panel accepts dynamic props and still honors explicit project paths.
 - [interface] Expose `ExpectedSignature.toJsonValue`, `InterfaceType.toJsonValue`,
   `InterfaceEffect.toJsonValue`, `ClassifiedSignature.toExpectedSignatureJsonValue`,
   and `Lean.ToJson` instances so callers can embed the canonical wire projection
   as `Lean.Json` without parsing `toJson` (#443).
 - [infoview] Lake precompiles the asset and package RPCs to speed up widget
   edits. Clean builds now compile native dependencies. `VirInfoviewCore`
   builds only the handle types. Use `VirInfoviewAssets` for asset serving
   or `VirInfoviewServer` for package generation (#448).
 - [resources] Overlap runtime module and Wasm downloads with streaming program
   pack retrieval once the verified runtime manifest and canonical program
   descriptor pass compatibility checks, cancelling outstanding downloads on
   the first failure (#445).
 - [runtime] Register `isExclusiveUnsafe` (`lean_is_exclusive_obj`) in the
   built-in native extern table; programs using `isExclusiveUnsafe` require a
   Wasm runtime built from this revision or later (#442).
 - [browser] Use `Browser.DomM.onRejected` with an abort signal to recover
   exceptions from either `onSettled` handler. Successful requests skip the
   recovery callback. Use `Js.Promise.catchVoid` for native void handlers (#438).
 - [browser] Scroll an element into view with `element.scrollIntoView`, or only as
   far as needed with `block := .nearest`. Read an element's layout size with
   `getOffsetHeight` and `getOffsetWidth` (#433).
 - [js] Under `open scoped Lean.Vir.Js`, pass any JavaScript value where `Js.Any`
   is expected: `port.postMessage payload` needs no `Js.erase`. Lean values still
   need an explicit conversion (#432).
 - [browser] Pass optional JavaScript parameters as optional Lean arguments, as
   in `ctx.fill .evenodd`, `canvas.toDataURL type (quality := some 0.8)` and
   `controller.abort (reason := why)`. Replace `postMessageWithTransfer` with
   `postMessage message (transfer := buffers)` and `Worker.createWithOptions`
   with `Worker.create url (options := options)`. `History.pushState` and
   `replaceState` take an optional `Js.String` URL in place of a nullable one:
   leave it out instead of passing `null`. `fillPath` and `clipPath` take a
   `CanvasFillRule` in place of a string. A number passed to `History.go` or
   `roundRect` now needs `some`: `history.go (some (-1))`,
   `ctx.roundRect x y w h (some 4)` (#428).
 - [ui] Start abortable tasks with `UI.React.useCommittedEffect` in Lean or
   `useCommittedEffect` from `lean-vir/react-host-bindings` in native React.
   Each setup receives a fresh signal and an `isCurrent` check for publishing
   results. The task survives Suspense and retires before replacement layout.
   Remove the Lean `onSetupError` argument. Uncaught setup errors propagate to
   React after cleanup. For a request that throws before returning a promise,
   [handle the thrown value as a rejection](docs/guides/REACT.md#committed-attempt-async-effects-uireactusecommittedeffect).
 - [ui] Isolate subtree render errors with `UI.React.errorBoundary` and read
   the enclosing boundary's per-mount `AbortSignal` via
   `UI.React.useBoundarySignal` (or `useBoundarySignal()` from
   `lean-vir/react-host-bindings` in native JavaScript React children). Supports
   failure-scoped `retry`, `Object.is` `resetKey` resets, guarded `onError`,
   fatal runtime retirement rethrow, and an optional `staticFallback`
   SSR/hydration gate.
 - [jsx] Use Lean's HTML grammar for `jsx%{...}`. Inline spaces now
   produce text children, multiline text joins with spaces, and text and
   quoted attributes decode character references. Escape literal ampersands
   as `&amp;`, use `<br/>` for void elements, and pass exact text through
   `{Html.text s}`. Bare attributes pass `true`. For macros, replace the
   retired `virProofWidgetsJsx*` categories, the `jsxTag` and `jsxText`
   parsers, and their helpers with `Lean.Html.Syntax` views (#197, #424).
 - [infoview] In the file declaring `vir_proof_widget`, pair the ordinary
   import of each application root with a plain `meta import` so Lake
   refreshes the embedded program when a private helper changes. On Lean
   4.37.1, `meta import all` can miss these changes (#439).
 - [infoview] Import `acquireRuntimeWasm` from VIR's widget module to read
   verified embedded Wasm or raw bytes from a project path. Concurrent reads
   with the same session and expected runtime ID share one RPC. Each caller
   can cancel independently or transfer its bytes to a worker (#427).
 - [ui] Import `Vir.UI` to share dismissal across DOM panels and React
   popups. With `UI.addDismissLayer doc signal ...`, Escape goes to the newest
   layer. An outside press or focus change can close several layers. Use
   `UI.DismissReason` to distinguish these cases (#413).
 - [ui] Import `Vir.UI.React` and change the prefix from `React.Hooks` to
   `UI.React` for `useDismiss`, `useFloating`, `useRovingFocus`, `useLeanRef`
   and `useBrowserLayoutEffect`. The ordinary React hooks keep their names.
   For geometry tracking use `UI.observeGeometry anchor popup update signal`
   from `Vir.UI`.
 - [browser] Name the type of a selector, as in `doc.querySelector ".new-todo"
   (as := HTMLInputElement)`. Use `localStorage` and `sessionStorage`, dataset
   entries, `insertAdjacentHTML`, `Event.create`, `CustomEvent.create`,
   `EventTarget.create`, `dispatchEvent` and `classList.toggle name
   (force := true)`. `Js.JSON.stringify` writes JSON, and `Js.Date.now` gives the
   time (#421).
 - [js] Test an optional callback with `Js.Function.isFunction`, which is `false`
   for a React prop such as `failed && onRetry` when there is no callback
   (#409, #426).
 - [runtime] Programs can convert a `Float` with `toUInt16`, `toInt8`, `toInt16`,
   `toInt32`, `toUSize` and `toISize`. Before, packaging rejected them (#426).
 - [browser] Make requests with `fetch js#"/api" (← js%{ method := .post,
   body := ← text.toJs })`. HTTP methods (`RequestMethod`) and other fixed
   options are checked by Lean, native constructors stay close to JS
   (`Headers.create`, `URLSearchParams.create`, `Blob.create`), and conversions
   from Lean text and bytes are explicit (`String.toJs`,
   `Js.Uint8Array.ofBytes`, `Blob.ofString`, `Blob.ofBytes`). Invalid header
   names or values throw synchronously in `Headers.append`/`set` rather than
   rejecting `fetch`. This replaces v4.37.1's
   `Fetch.fetch url (.ofJs init)` (#399, #411).
 - [react] Hydrate server-rendered roots with `React.Root.hydrate`, supporting
   per-root `identifierPrefix` and an optional guarded `onRecoverableError`
   callback that preserves the original JavaScript error value and skips entry
   after program retirement. Existing hosts that do not expose `hydrateRoot`
   keep working when hydration is unused (#408).
 - [browser] `Vir.Browser` now includes `Vir.Browser.Workers`. Create and
   terminate Web Workers, send native messages through workers and ports, and
   transfer buffers with `postMessage message (transfer := buffers)` (#418). See the
   [Worker guide](docs/guides/WORKERS.md).
 - [browser] `DomM.onSettled promise onFulfilled onRejected (signal := signal)`
   skips both callbacks once the signal aborts or the runtime is disposed,
   fulfilling the returned promise with `undefined` while keeping
   `promise.then(f, g)` semantics and exact live rejections (#407).
 - [infoview] Import `Vir.Infoview` and use `show_panel_widgets [local MyWidget.widget]`
   after `vir_proof_widget View`. Generated props now serve Wasm from the runtime
   pack (#406, #414). Set `wasmPath` explicitly to load a project file. Rename any
   custom `widget` definition in the same namespace. For widgets, replace
   `import Vir.Infoview.Runtime` with `import Vir.Infoview`.
 - [js] Loop over a `Js.Array`, `Js.NodeList` or `DOMRectList` directly, with
   `for img in ← root.querySelectorAll "img" do ...`. As with `for...of`, the
   loop sees changes that its body makes to the list (#404).
 - [compiler] `prepareWidgetPackage` now returns typed errors. Use
   `error.diagnostics` for admission decisions and `error.report` for display.
   Store callable contracts as `ExpectedSignature` and check them with `.matches` (#417).
 - [resources] Import `Vir.Resources.Members` to read ordered IR files with
   `Bundle.programMembers` and the runtime ID, descriptor and Wasm file with
   `Bundle.runtimePayload` directly from embedded bundles (#410).
 - [browser] `querySelectorAll "img"` and `createElementNS` with the SVG or HTML
   namespace now give typed elements, as in TypeScript. `addEventListener` takes
   `(once := true)` and `(passive := true)`, and `(← Performance.current).now`
   reads the clock. Replace the removed `event.targetOption` with
   `(← event.getTarget).as? Element`, and `event.currentTargetOption` with
   `(← event.getCurrentTarget).as? Element` (#402).
 - [browser] Read a response's headers, URL and bytes with `getHeaders`,
   `getUrl`, `arrayBuffer`, `bytes` and `blob`, and copy it with `clone`.
   `fetch` takes `referrer` and `referrerPolicy`. `FormData.append` and `set`
   also take a `Blob`, and `appendFile` and `setFile` name the file (#400).
 - [infoview] A custom widget module that imports VIR's widget can take
   `prepareRuntime` and the error classes from it, to open more programs
   without bundling a second copy of VIR's JavaScript loader (#403).
 - [browser] `querySelector "form"` gives an `HTMLFormElement` (#399).
 - [browser] Chain promises with `promise.then fun value => ...` and
   `promise.catch fun e => ...`, as in JavaScript. The callback is an ordinary
   Lean function that returns a JavaScript value, a promise or nothing. They
   replace `DomM.thenValue`, `DomM.thenPromise`, `DomM.thenVoid` and
   `DomM.catchPromise`. The rejection callbacks of `catch` and `DomM.onSettled`
   receive the `Error` that `try … catch e` gives, in place of `Js.Any` (#398).
 - [runtime] Pass `requireHostBindings: true` to reject a program with missing
   host bindings before any Lean code runs. The error lists every missing
   target. By default, a missing binding still throws only when Lean calls
   it (#396).
 - [runtime] Export the error classes `LeanError`, for errors that Lean code
   does not catch, `LeanArgumentError`, for arguments that do not fit their
   Lean type, and `ProgramCreationError`. Use them, or `error.name`, instead of
   matching messages. These errors were named `Error` or `TypeError` before (#394).
 - [sdk] Ship TypeScript declarations for the SDK entry modules and the
   resource bundle's `createProgram`. Describe your exports with an interface
   to have `call` checked. No TypeScript tools are needed to use VIR. (#389)
 - [examples] Retire the demo pet controls with their browser provider.
   After a trapped callback, reinitialization attaches one fresh listener
   per control. `Tamagotchi.uiMountFromDom` now returns an optional native
   cleanup function in place of the listener count (#364).
 - [runtime] Convert values faster between JavaScript and Lean. String
   arguments are no longer checked for valid UTF-8 a second time, and array
   and `Lean.Json` results are built with plain assignment (#388).
 - [react] Add `UI.React.useLeanRef` to persist a mutable Lean `RuntimeRef` across
   renders, Strict Mode replay, and `<Suspense>` hide/reveal without manual
   `useRef`/`JSL` boilerplate, and document layout vs. passive effect lifetimes
   under `<Suspense>` (#378).
 - [infoview] Keep copy feedback tied to the latest click. Hiding the goal
   panel cancels pending feedback, and clipboard cleanup can run after
   runtime disposal (#360).
 - [infoview] Forward a component's `throw null` to the surrounding React
   error boundary without retrying the failed child unnecessarily (#383).
 - [react] Pass a Lean `do` block to `React.Hooks.useEffect` or
   `UI.React.useBrowserLayoutEffect`. Return a cleanup action or `none`.
   For cancellation, pass `fun signal => do ...` and use the signal with
   listeners, geometry tracking or requests (#361). Use `deps#[target, handler]`
   to build a native dependency array for effects, `useMemo` and `useCallback`.
   Use `open Lean.Vir` for qualified hook names and `open scoped Lean.Vir.React`
   for `deps#[...]`. The browser demo now mounts
   `ReactTamagotchi.View` and unmounts its root before disposing VIR.
 - [react] `UI.React.useFloating` cancels pending pointer leave and disconnects
   observers when Suspense hides the owner. It reconnects on reveal even
   when React reuses a memoized popup.
 - [browser] Use `signal.subscribe source fun value => ...` for native sources
   that return a synchronous unsubscribe function. Cleanup also runs if the
   first notification closes the owner during setup. Schedule a cancellable
   timeout with `signal.delay? action ms`. It returns `none` if the signal
   has already aborted (#361).
 - [infoview] Clear hover timers on hide or unmount and disconnect popups
   even if the host retires first (#361). Replace `HoverDom.observe` with
   `UI.observeGeometry` from `Vir.UI` and `HoverDom.rect` with
   `element.getBoundingClientRect`.
 - [browser] Listen with a Lean function whose argument is typed by the event
   name, as in `input.addEventListener "keydown" fun ev => ...`. An event that does
   not have the promised type throws a `TypeError`, and the listener does not
   run. The form that takes an `EventListener` is now `addEventListenerHandle`.
   Remove `Browser.Internal.guardedListener` and pass the function and
   `(signal := signal)` to `addEventListener` (#393).
 - [browser] `doc.createElement "canvas"` returns an `HTMLCanvasElement`.
   `querySelector` and `closest` type tag names in the same way, including SVG
   tags. All three also take a Lean `String`. An element that does not
   have the promised type throws a `TypeError` (#392).
 - [browser] Narrow a view with `x.as? View`, as in
   `element.as? HTMLCanvasElement` or `event.as? KeyboardEvent`. Each cast is
   generated from a native getter brand, so it also accepts values from other
   frames. The `fromElement`, `fromEvent`, `fromSVGElement`, `Element.fromAny`
   and `EventTarget.asElement` helpers and their `Nullable` variants are
   removed. `HTMLCanvasElement` now accepts canvases from other frames, and
   `ElementCSSInlineStyle` accepts only HTML, SVG and MathML elements (#356).
 - [browser] `x.as? View` and `e.as? DOMException` keep the original value
   without reading its `then` property. Rebuild programs with the matching
   runtime for the new private `browser.<view>.hasBrand` targets (#381).
 - [browser] Generated binding documentation names each optional JavaScript
   parameter a call leaves out, with its TypeScript type (#357).
 - [lean] `RuntimeM`, `DomM` and `ReactM` have one error type,
   `Lean.Vir.Error`: a Lean error (`.lean message`) or a thrown JavaScript
   value (`.js value`). Untyped `catch`, `<|>`, `throw e` and `observing` now
   cover JavaScript throws, as `catch (e)` does in TypeScript. `Js.Exception`,
   `RuntimeFailure` and typed `catch e : Js.Exception` or `catch e : IO.Error`
   are removed. Write `throw (.new "…")` for `throw (IO.userError "…")` and
   `throw (.js value)` for `throwThe Js.Exception ⟨value⟩` (#370).
 - [lean] `RuntimeM` is no longer `IO`. It runs over a world only VIR creates,
   so Lean's `IO` functions, which do not work in the browser, no longer
   type-check in VIR code, even after unfolding `RuntimeM`. `RuntimeRef` is an
   `ST.Ref` of that world. Native code runs an action with `RuntimeM.run`
   (#370).
 - [lean] Read a caught error as TypeScript does: `e.name?`, `e.message`,
   `e.as? View` for `instanceof`, and `e.toJs` to convert it to a JavaScript value.
   `Js.Error` views any `Error` from any realm, and `Js.Error.create` makes
   one (#371).
 - [lean] `@[vir_export]`, `@[vir_startup]`, callbacks and `@[vir_js]` imports
   reject Lean's `IO`, which does not run in the browser. Change `IO α` to
   `RuntimeM α`, `throw (IO.userError "…")` to `throw (.new "…")`, and drop
   `RuntimeM.run`. For state shared by exports, replace
   `initialize r : IO.Ref α ← IO.mkRef a` with
   `initialize r : RuntimeRef α ← (RuntimeRef.new a).run` (#372).
 - [build] Libraries with `precompileModules` can import `Vir.Runtime` and
   export `RuntimeM` actions. It has its own Lake library, `VirRuntime`
   (#372).
 - [runtime] `dispose()` reports a fallback diagnostic if an error from
   background cleanup cannot be formatted. The original fatal error stays
   in `runtime.failure` (#382).
 - [runtime] Every synchronous `RuntimeM`/`DomM`/`ReactM` host-binding throw,
   missing binding, wrong arity, conversion error, and unexpected Promise is
   now catchable in Lean as `Lean.Vir.Error.js` (no per-provider recovery
   marker). Uncaught `.js` values leave exports, callbacks, and startup hooks
   with exact JavaScript identity; uncaught `.lean` errors throw
   `new Error(message)` without `"IO action/callback failed"` prefixes. Failed
   rollback (`AggregateError`), resource-root exhaustion, pure-import throws,
   and Wasm traps permanently retire the runtime across synchronous re-entry
   (#375).
 - [browser] Correct the documented failures of `Location.replace`. A parent
   can replace its cross-origin child's location. The selector recovery
   example now checks both the DOM exception type and its name (#384).
 - [browser] Narrow a caught DOM failure with `e.as? DOMException` and read its
   `getName` and `getMessage`. The documentation of 28 browser bindings names
   the errors they can throw, such as a SyntaxError for an invalid
   selector (#368).
 - [browser] Narrow a nullable value in one step, as in
   `(← event.getTarget).as? HTMLInputElement`. `as?` also works on
   `Js.UndefinedOr`, and null or undefined gives `none` (#380).
 - [browser] Read and set the text selection of an input with
   `getSelectionStart`, `getSelectionEnd`, `setSelectionStart`,
   `setSelectionEnd` and `setSelectionRange`. The getters return
   `Js.Nullable (Js Float)`. Read one with `.toFloat?`, which gives an
   `Option Float` (#380).
 - [browser] Pass any arm of a TypeScript union directly, as in
   `ctx.setFillStyle gradient`, `ctx.drawImage canvas 0 0` and
   `el.replaceChildren (← js#[link])`. Read one back with `as?`, as in
   `(← ctx.getFillStyle).as? Js.String`, if the target has a native check. The `CanvasStyle.of…`,
   `CanvasImageSource.of…`, `NodeOrText.of…` and `HiddenState.of…` helpers are
   removed. Write `ctx.setFillStyle (← "#fff".toJs)` for `CanvasStyle.ofString`
   and `el.setHidden (← JsValue.ofBool b)` for `HiddenState.ofBool` (#385).
 - [lean] `js#[…]` converts its elements to the expected element type, so
   `let children : Js.Array NodeOrText ← js#[text, link]` type-checks (#385).
 - [packages] Resource compatibility advances from 24 to 28 for the browser
   bindings, object literals, committed effect signature and new error layout.
   Wasm reads the message directly from `Lean.Vir.Error.lean`. Rebuild programs
   and deploy JavaScript and Wasm from the same VIR revision (#356, #361, #370,
   #450).

# VIR v4.37.1
------------------------------

 - [lean] Use Lean 4.37.1 with the matching VIR SDK and browser runtime.
 - [packages] Resource compatibility advances from 22 to 24. Rebuild programs
   and deploy JavaScript and Wasm from the same VIR revision. Package format
   14, runtime ABI 5 and interface manifest 17 are unchanged (#345, #346).
 - [codec] Read published `json-safe-v1` data in native Lean with
   `Vir.Interface.JsonSafeReader.generate`. Decoding errors include the
   failing field or array index. Generated readers and writers now select
   their own helpers even when names overlap across namespaces (#353).
 - [browser] Use `Browser.AbortSignal.setup` with standard React effects to
   give each setup its own signal. Use `Js.Function.unlessAborted` on both
   Promise branches to skip retired callbacks before Lean entry. Combine
   lifetimes with `Browser.AbortSignal.any` and check `aborted` after reentry (#345).
 - [react] Read normalized synthetic keys and typed native keyboard flags,
   check component types with `ElementType.fromComponent?`, and share the
   `useDismiss` popup press state with a blur handler (#346).
 - [js] Reuse native property keys and small numeric indices across renders
   with `Js.Object.Key` and `Js.Number.IndexTable` (#346).
 - [infoview] Widgets now target React 19 and import `createRoot` from
   `react-dom/client`. Update React 18 editor hosts before upgrading VIR.
   Lean extension 0.0.246 provides the required modules (#348).
 - [infoview] Resume pending widget loads when React Suspense reveals the
   shell. Preserve fatal errors across refreshes and release unpublished
   replacements when a load is interrupted (#348).
 - [infoview] Subscribe to file progress, server stops and restarts. Preserve
   the selection range when revealing a location in the editor (#346).
 - [infoview] Keep late type popups and clipboard feedback from appearing
   on replacement goals. Position popups before paint and skip callbacks
   after runtime disposal (#349).
 - [browser] Browser host providers for TypeScript members and reviewed
   protocol accesses are now generated from the binding records. Provider maps
   keep their keys and behavior. Generated receiver parameters lower whole
   acronyms, such as `url` and `htmlElement`; update callers that pass them by
   name (#350).
 - [build] Support Lean 4.38 nightly changes to WASI exit handling and
   interpreter lookups. The build checks argument ownership before
   compiling the interpreter (#347, #354).
 - [build] Wasm linker warnings now stop the build. If a client provider
   triggers a signature mismatch, check its parameter and return types
   against the generated wrapper and runtime declarations (#354).

# VIR v4.37.0
------------------------------

 - [lean] Support Lean 4.37.0 with a matching browser runtime and SDK.
 - [packages] Rebuild programs with the matching SDK and deploy JavaScript
   and Wasm from the same VIR revision. This update uses package format 14,
   runtime ABI 5 and resource compatibility 22. The interface manifest stays
   at version 17 (#343).
 - [runtime] Catch synchronous throws from the built-in `Js.JSON.parse` and
   `Js.decodeURIComponent` providers with `catch e : Js.Exception`. Untyped
   `catch` and `<|>` still compile but now skip these recoverable throws.
   Move unconditional cleanup to `finally` (#343).
 - [lean] `RuntimeM` now uses `EIO RuntimeFailure`. Code that used
   `unfold RuntimeM` to run `IO` no longer compiles. Keep ordinary `IO` in
   the outer block and call `RuntimeM.run` there. See the
   [error-handling rules](docs/guides/JS_EXCEPTIONS.md#runtimem-is-not-io) (#343).
 - [infoview] Import `Vir.Infoview.Widget` without installing Node or npm.
   Lake embeds the widget from the runtime pack. For unpublished revisions,
   set `VIR_RUNTIME_PACK` to the matching local pack. Core and binding
   imports work without a pack (#323, #334).
 - [infoview] Load `createRoot` from the entry point provided by the host.
   Widgets now work with both React 18 and React 19 in Infoview (#338).
 - [react] Render portals with `React.createPortal` and give each root a
   distinct ID prefix with `Root.createWithPrefix`. Use `Hooks.useRovingFocus`,
   `Hooks.useDismiss` and `Hooks.useFloating` for keyboard navigation,
   dismissal and popup placement (#333).
 - [react] Handle Escape and focus changes immediately after opening a
   popup. The last popup opened gets Escape first. Set `consumeEscape` on
   `useDismiss` to claim it when focus is elsewhere. Set `pointerOpened` on
   `useFloating` to dismiss previews when the pointer leaves a previously
   focused trigger. Unchanged groups keep their tab stops (#336, #337).
 - [browser] Read and update browser history, inspect URL components and use
   native JavaScript strings (#322). Use `js#"hello"` for literals and
   `let label ← text.toJs` for computed Lean strings (#340).
 - [lean] Derive JSON-safe writers and browser decoders for shared types.
   Array and list decoding errors identify the failing element by index
   (#318, #333).
 - [runtime] Pass `Float64Array` to Lean functions that take `FloatArray`.
   Each returned array owns a transferable buffer (#321).
 - [runtime] Track downloads and startup with `onProgress`. Reuse verified
   assets across program instances with `prepareProgramAssets` (#320).
 - [runtime] Reduce allocations during package validation, reuse validated
   manifests at startup and check object ABI support once per runtime entry.
   Quickstart now displays initialization errors (#330, #331, #332).
 - [build] Compile independent Wasm objects and generate browser packages
   in parallel. Set `VIR_WASM_JOBS=1` or `VIR_PACKAGE_JOBS=1` to run the
   corresponding phase serially (#328, #329).
 - [build] Adapt package generation and the Wasm interpreter to changes in
   Lean 4.38 nightly IR literals and call-site module metadata (#324, #342).

# VIR v4.37.0-rc2
------------------------------

 - [lean] Support Lean 4.37.0-rc2 with matching browser runtime and SDK builds (#304).

# VIR v4.37.0-rc1
------------------------------

 - [lean] Support Lean 4.37.0-rc1 with a matching browser runtime and SDK (#280).

# VIR v4.36.0
------------------------------

 - [runtime] Prepare a verified runtime before opening owned programs from in-memory
   package bytes, sharing callable-contract validation, cancellation and disposal
   with URL loading. Preparation and byte creation use explicit cancellation;
   URL acquisition keeps its deadline (#278).
 - [lean] Support Lean 4.36.0 with a matching browser runtime and SDK.

# VIR v4.36.0-rc2
------------------------------

 - [lean] Support Lean 4.36.0-rc2, with matching browser runtime and SDK.
 - [runtime] Support byte-array size, mutation and equality, Float conversion
   and minimum/maximum, and proof-bearing character construction (#270).

# VIR v4.36.0-rc1
------------------------------

 - [lean] Support Lean 4.36.0-rc1 (#266).
 - [packages] Adapt package extraction to Lean's updated compiler metadata and
   reject unsupported spill-based interpreter instructions (#266).
 - [tests] Retain complete resource-test output and check expected diagnostics
   and timeout behavior (#266).
