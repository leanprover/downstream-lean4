/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { readIrPackageInfo } from "../../scripts/packages/irpkg-format.mjs";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { assert, createRuntimeModuleProject, join, readFile } from "./shared.mjs";

const directory = await mkdtemp(join(tmpdir(), "vir-js-interfaces-"));
try {
  const project = await createRuntimeModuleProject(join(directory, "modules"), {
    ViewLeft: `module
public import Vir.Js.Types
meta import Vir.Host
public section
namespace Views
open Lean.Vir
@[vir_js_interface] structure Left extends Js.ObjectRef where
  private mk ::
@[vir_js "views.left"] opaque Left.echo (value : @& Left) : RuntimeM Left
end Views
`,
    ViewRight: `module
public import Vir.Js.Types
meta import Vir.Host
public section
namespace Views
open Lean.Vir
@[vir_js_interface] structure Right extends Js.ObjectRef where
  private mk ::
end Views
`,
    ViewClient: `module
public import Vir.Browser
public import ViewLeft
public import ViewRight
meta import Vir.Attributes
meta import Vir.Compiler.Interface.Classify.Signature
public section
namespace Views
open Lean.Vir
@[vir_js_interface "DiamondView"] structure Diamond extends Left, Right where
  private mk ::
@[vir_js_interface] structure Child extends Diamond where
  private mk ::
abbrev Canvas := Child

@[vir_js_interface] structure Phantom (_α : Sort u) : Type where
  private mk ::
  handle : JsHandle
def Phantom.unsafeFromHandle {α : Sort u} (handle : JsHandle) : Phantom α := ⟨handle⟩
instance {α : Sort u} : JsHandleView (Phantom α) where
  toHandle := Phantom.handle
  unsafeFromHandle := Phantom.unsafeFromHandle
@[vir_js_interface] structure NestedPhantom (α : Sort u) : Type where
  private mk ::
  view : Phantom α
abbrev Indexed := NestedPhantom (Type 1)

run_meta do
  let .ok (.resource name label .value) ← Vir.Interface.interfaceType (Lean.mkConst \`\`Diamond)
    | Lean.throwError "expected a registered diamond view"
  unless name == \`\`Diamond && label == "DiamondView" do
    Lean.throwError "lost the nominal declaration or the custom label"

@[vir_js "views.echo"] opaque echo (value : @& Canvas) : RuntimeM Canvas
@[vir_js "views.callback"] opaque applyView (callback : Canvas → RuntimeM Canvas)
    (value : Canvas) : RuntimeM Canvas
@[vir_js "views.standalone"] opaque echoStandalone (value : @& Phantom String) :
    RuntimeM (Phantom String)
@[vir_js_explicit_conversion "views.convert"] opaque fromText (text : String) : RuntimeM Diamond
@[vir_js "views.promise"] opaque makePromise (_ : Unit) : RuntimeM (Js.Promise (Js String))
@[vir_js "views.any"] opaque getAny (_ : Unit) : RuntimeM Js.Any
abbrev Async (α : Type) := Js.Promise α
abbrev PromiseView := Async (Js String)
abbrev ResultView (F : Type → Type) := Js.Nullable (F (Js String))
abbrev FamilyResult := ResultView (fun α => Async α)
example : FamilyResult = Js.Nullable PromiseView := rfl
@[vir_js "views.nullablePromise"] opaque getNullablePromise (_ : Unit) :
    RuntimeM (Js.Nullable PromiseView)
@[vir_js "views.familyPromise"] opaque getFamilyPromise (_ : Unit) : RuntimeM FamilyResult
@[vir_js "views.nestedPromise"] opaque getNestedPromise (_ : Unit) :
    RuntimeM (Js.UndefinedOr (Js.Nullable PromiseView))
@[vir_js "views.optionalView"] opaque echoOptional (value : @& Js.UndefinedOr Canvas) :
    RuntimeM (Js.UndefinedOr Canvas)

abbrev Retained (α : Type) := LeanRef.Handle α
abbrev JsView (F : Type → Type) (α : Type) := Js (F α)
abbrev FamilyRef (α : Type) := JsView (fun t => Retained t) α
abbrev LetRef (α : Type) := JsView (let F := fun t => Retained t; F) α
example (α : Type) : FamilyRef α = JSL α := rfl
example (α : Type) : LetRef α = JSL α := rfl
@[vir_js "js.leanRef"] private opaque pack {α : Type} (value : @& α) :
    RuntimeM (FamilyRef α)
@[vir_js "js.leanRef.value"] private opaque unpack {α : Type} (value : @& LetRef α) :
    RuntimeM α

@[vir_export] def echoView (value : Canvas) : RuntimeM Canvas := echo value
@[vir_export] def inherited (value : Canvas) : RuntimeM Left := value.echo
@[vir_export] def throughCallback (value : Canvas) : RuntimeM Canvas :=
  applyView (fun view => echo view) value
@[vir_export] def convert (text : String) : RuntimeM Diamond := fromText text
@[vir_export] def indexed (value : Indexed) : Indexed := value
@[vir_export] def standalone (value : Phantom String) : RuntimeM (Phantom String) :=
  echoStandalone value
@[vir_export] def classRoundTrip (value : Js.ObjectRef) : Js.ObjectRef :=
  JsHandleView.unsafeFromHandle (JsHandleView.toHandle value)
@[vir_export] def promise (value : Unit) : RuntimeM (Js.Promise (Js String)) := makePromise value
@[vir_export] def any (value : Unit) : RuntimeM Js.Any := getAny value
@[vir_export] def nullablePromise (value : Unit) := getNullablePromise value
@[vir_export] def familyPromise (value : Unit) := getFamilyPromise value
@[vir_export] def nestedPromise (value : Unit) := getNestedPromise value
@[vir_export] def optionalView (value : Js.UndefinedOr Canvas) := echoOptional value
@[vir_export] def findPromise (values : Js.Array PromiseView)
    (predicate : Js.Function3 PromiseView (Js Float) (Js.Array PromiseView) (Js Bool)) :=
  values.find predicate
@[vir_export] def array (value : Js.Array Canvas) : Js.Array Canvas := value
@[vir_export] def arrayFirst (value : Js.Array (Phantom String)) : RuntimeM (Phantom String) :=
  value.get 0
@[vir_export] def nullable (value : Js.Nullable Canvas) : Js.Nullable Canvas := value
@[vir_export] def object (value : Js.Object) : Js.Object := value
@[vir_export] def castStringInDom (value : Js.Any) : Browser.DomM (Option (Js String)) := do
  let narrowed : Option (Js String) ← Js.cast? value
  return narrowed
@[vir_export] def retain (value : Nat) : RuntimeM Nat := do
  let ref ← pack value
  unpack ref
end Views
`,
    InvalidViews: `module
public import Vir.Js
meta import Vir.Host
meta import Vir.Compiler.Interface.LibraryAdapters
public section
open Lean.Vir
@[vir_js_interface] class ViewClass where
  handle : JsHandle
@[vir_js_interface] structure TooMany where
  handle : JsHandle
  extra : Bool
@[vir_js_interface] structure WrongField where
  value : Nat
@[vir_js_interface] structure Refined where
  handle : JsHandle
  proof : True
@[vir_js_interface] structure Recursive where
  handle : JsHandle
  next : Option Recursive
@[vir_js_interface] inductive SumView where
  | left (handle : JsHandle)
  | right (handle : JsHandle)
structure Untagged where
  handle : JsHandle
@[vir_js_interface] structure WrapsUntagged where
  value : Untagged
@[vir_js_interface] structure StoresParameter (α : Type) where
  value : α
@[vir_js_interface] structure StoresAlongsideHandle (α : Type) where
  handle : JsHandle
  value : α
@[vir_js_interface] structure HigherView : Type 1 where
  handle : JsHandle
structure EarlyView where
  handle : JsHandle
def replaceEarly (handle : JsHandle) : EarlyView := ⟨handle⟩
attribute [implemented_by replaceEarly] EarlyView.mk
attribute [vir_js_interface] EarlyView

@[vir_js_interface] structure NominalRef (_α : Type) where
  handle : JsHandle
@[vir_js "js.leanRef"] private opaque nominalBox {α : Type} (value : @& α) :
    RuntimeM (NominalRef α)
@[vir_js "js.leanRef.value"] private opaque nominalUnbox {α : Type} (value : @& NominalRef α) :
    RuntimeM α
@[vir_js "js.leanRef"] private opaque optionalBox {α : Type} (value : @& α) :
    RuntimeM (Js.Nullable (JSL α))
@[vir_js "js.leanRef.value"] private opaque optionalUnbox {α : Type}
    (value : @& Js.UndefinedOr (JSL α)) : RuntimeM α
@[vir_js "views.bare"] opaque bare (handle : JsHandle) : RuntimeM Js.ObjectRef
@[vir_js "views.dictionary"] opaque dictionary {α : Type} [JsHandleView α]
    (value : Js.ObjectRef) : RuntimeM Js.ObjectRef

structure AdapterFirst where
  handle : JsHandle
abbrev AdapterAlias := AdapterFirst
def decodeFirst (_ : String) : Except String AdapterAlias := .error "not callable"
def encodeFirst (_ : AdapterAlias) : String := ""
run_meta do
  Vir.Interface.registerClosedLibraryAdapter (Lean.mkConst \`\`AdapterAlias)
    (Lean.mkConst \`\`String) \`\`decodeFirst \`\`encodeFirst
attribute [vir_js_interface] AdapterFirst

@[vir_js_interface] structure InterfaceFirst where
  handle : JsHandle
def decodeSecond (_ : String) : Except String InterfaceFirst := .error "not callable"
def encodeSecond (_ : InterfaceFirst) : String := ""
run_meta do
  Vir.Interface.registerClosedLibraryAdapter (Lean.mkConst \`\`InterfaceFirst)
    (Lean.mkConst \`\`String) \`\`decodeSecond \`\`encodeSecond
`,
    LateViews: `module
public import Vir.Js
public section
namespace LateViews
open Lean.Vir
@[vir_js_interface] structure Left extends Js.ObjectRef where
  private mk ::
@[vir_js_interface] structure Right extends Js.ObjectRef where
  private mk ::
@[vir_js_interface] structure Diamond extends Left, Right where
  private mk ::
def replaceRight (value : Js.ObjectRef) : Right := ⟨value⟩
attribute [implemented_by replaceRight] Right.mk

structure LateRight extends Js.ObjectRef where
  private mk ::
@[vir_js_interface] structure LateDiamond extends Left, LateRight where
  private mk ::
@[vir_js "views.hiddenDiamond"] private opaque hiddenDiamond (value : Js.ObjectRef) :
    RuntimeM LateDiamond
attribute [vir_js_interface] LateRight
def replaceLateRight (value : Js.ObjectRef) : LateRight := ⟨value⟩
attribute [implemented_by replaceLateRight] LateRight.mk

@[vir_js_interface] private structure Hidden where
  handle : JsHandle
@[vir_js "views.hidden"] private opaque hidden (value : Js.ObjectRef) : RuntimeM Hidden
private def replaceHidden (handle : JsHandle) : Hidden := ⟨handle⟩
attribute [implemented_by replaceHidden] Hidden.mk
def hiddenRoundTrip (value : Js.ObjectRef) : RuntimeM Js.ObjectRef := do
  let result ← hidden value
  return Js.ObjectRef.unsafeFromHandle result.handle
end LateViews
`,
    LateAdmission: `module
public import LateViews
public section
open Lean.Vir
@[vir_js "views.late"] opaque lateImport (value : LateViews.Right) : RuntimeM LateViews.Right
@[vir_js "views.lateDiamond"] opaque lateDiamondImport (value : LateViews.LateDiamond) :
    RuntimeM LateViews.LateDiamond
`,
    LateClient: `module
public import LateViews
meta import LateViews
meta import Vir.GeneratePackage.Interface.Collect
public section
open Lean.Vir
abbrev View := LateViews.Diamond
def diamondEcho (value : View) : View := value
def lateDiamondEcho (value : LateViews.LateDiamond) : LateViews.LateDiamond := value
def callHidden (value : Js.ObjectRef) : RuntimeM Js.ObjectRef := LateViews.hiddenRoundTrip value

run_meta do
  let env ← Lean.getEnv
  let some owner := env.getModuleIdxFor? (Lean.Name.str (Lean.Name.mkSimple "LateViews") "Diamond")
    | throwError "expected the defining module for the late views"
  for (target, replacement) in #[("views.hidden", "replaceHidden"),
      ("views.hiddenDiamond", "replaceLateRight")] do
    let some (name, _) := (virJsAttr.ext.getModuleEntries env owner).find?
        (fun (_, data) => data.target == target)
      | throwError "expected the captured private import signature for {target}"
    unless (env.find? name).isNone do
      throwError "the downstream environment must only see the captured signature"
    let symbol := Vir.HostMetadata.HostImportMarker.hostImport.externSymbol target
    let decl : Lean.IR.Decl := .extern name #[default, default] .object {
      entries := [.standard (Lean.Name.mkSimple "all") symbol] }
    let .error diagnostic ← Vir.GeneratePackage.hostImportFor 0 { source := "LateClient", decl }
      | throwError "captured private import {target} with a replaced constructor was accepted"
    unless (diagnostic.reason.splitOn "has replacement implementation").length == 2 &&
        (diagnostic.reason.splitOn replacement).length == 2 do
      throwError "expected a constructor replacement diagnostic for {target}, got {diagnostic.reason}"
`,
  });
  const built = project.build(["ViewClient"]);
  assert.equal(built.status, 0, built.stderr + built.stdout);
  const irpkg = join(directory, "views.irpkg");
  const generated = project.runVirIrpkg([
    irpkg, join(directory, "views.report.md"), "--target-marked-module", "ViewClient",
  ]);
  assert.equal(generated.status, 0, generated.stderr + generated.stdout);

  const bytes = await readFile(irpkg);
  const { manifest } = readIrPackageInfo(bytes);
  const imports = new Map(manifest.hostImports.map(entry => [entry.target, entry]));
  const exports = new Map(manifest.exports.map(entry => [entry.entry, entry]));
  function checkResource(type, name, jsKind = "value") {
    assert.equal(type.native.type.tag, "resource");
    assert.equal(type.native.metadata.declaration, name);
    assert.equal(type.native.metadata.jsKind, jsKind);
    assert.equal(type.value.tag, "jsReference");
  }
  checkResource(exports.get("Views.echoView").args[0].type, "Views.Child");
  checkResource(exports.get("Views.echoView").result, "Views.Child");
  checkResource(exports.get("Views.indexed").result, "Views.NestedPhantom");
  checkResource(exports.get("Views.classRoundTrip").result, "Lean.Vir.Js.ObjectRef");
  checkResource(imports.get("views.standalone").result, "Views.Phantom");
  checkResource(imports.get("views.left").args[0].type, "Views.Left");
  checkResource(imports.get("views.convert").result, "Views.Diamond");
  assert.equal(imports.get("views.convert").boundary, "explicitConversion");
  for (const target of ["views.echo", "views.left", "views.callback", "views.convert", "views.standalone"]) {
    assert.equal(imports.get(target).erasedPrefixArgs, 0);
  }
  const callback = imports.get("views.callback").args[0].type;
  assert.equal(callback.value.tag, "function");
  checkResource({ native: callback.native.metadata.signature.args[0], value: callback.value.args[0] }, "Views.Child");
  checkResource({ native: callback.native.metadata.signature.result, value: callback.value.result }, "Views.Child");

  checkResource(imports.get("views.promise").result, "Lean.Vir.Js.Promise", "promise");
  checkResource(imports.get("views.any").result, "Lean.Vir.Js.Any", "any");
  checkResource(imports.get("views.nullablePromise").result, "Lean.Vir.Js.Nullable", "promise");
  assert.deepEqual(imports.get("views.familyPromise").result, imports.get("views.nullablePromise").result);
  checkResource(imports.get("views.nestedPromise").result, "Lean.Vir.Js.UndefinedOr", "promise");
  checkResource(imports.get("js.array.find").result, "Lean.Vir.Js.UndefinedOr", "any");
  checkResource(imports.get("views.optionalView").result, "Lean.Vir.Js.UndefinedOr");
  checkResource(exports.get("Views.array").result, "Lean.Vir.Js.Array");
  checkResource(exports.get("Views.nullable").result, "Lean.Vir.Js.Nullable");
  checkResource(exports.get("Views.object").result, "Lean.Vir.Js.Object");
  checkResource(imports.get("js.leanRef").result, "Lean.Vir.JSL", "leanRef");
  checkResource(imports.get("js.leanRef.value").args[0].type, "Lean.Vir.JSL", "leanRef");
  assert.equal(imports.get("js.leanRef").boundary, "objectHandle");
  assert.equal(imports.get("js.leanRef.value").boundary, "objectHandle");

  const wasmBytes = await readFile(process.argv[2] ?? new URL("../../web/public/vir-upstream.wasm", import.meta.url));
  const promise = Promise.resolve("preserved");
  const object = { text: "view" };
  let optionalValue = promise;
  const runtime = await createVirRuntimeFactory({ wasmBytes, hostBindings: {
    "views.echo": value => value,
    "views.left": value => value,
    "views.callback": (apply, value) => apply(value),
    "views.standalone": value => value,
    "views.convert": text => {
      assert.equal(text, "view");
      return object;
    },
    "views.promise": () => promise,
    "views.any": () => promise,
    "views.nullablePromise": () => optionalValue,
    "views.familyPromise": () => optionalValue,
    "views.nestedPromise": () => optionalValue,
    "views.optionalView": value => value,
  } }).createRuntime({ irPackageSet: [bytes] });
  try {
    for (const name of ["echoView", "inherited", "throughCallback", "indexed", "classRoundTrip"]) {
      assert.equal(runtime.call(`Views.${name}`, object), object);
    }
    for (const value of [Symbol("token"), undefined, "union value", object]) {
      assert.equal(runtime.call("Views.standalone", value), value);
    }
    assert.equal(runtime.call("Views.convert", "view"), object);
    assert.equal(runtime.call("Views.promise", undefined), promise);
    assert.equal(runtime.call("Views.any", undefined), promise);
    assert.equal(runtime.call("Views.findPromise", [promise], () => true), promise);
    assert.equal(runtime.call("Views.findPromise", [promise], () => false), undefined);
    assert.equal(runtime.call("Views.nullablePromise", undefined), promise);
    assert.equal(runtime.call("Views.familyPromise", undefined), promise);
    assert.equal(runtime.call("Views.nestedPromise", undefined), promise);
    optionalValue = null;
    assert.equal(runtime.call("Views.nullablePromise", undefined), null);
    assert.equal(runtime.call("Views.familyPromise", undefined), null);
    assert.equal(runtime.call("Views.nestedPromise", undefined), null);
    optionalValue = undefined;
    assert.equal(runtime.call("Views.nestedPromise", undefined), undefined);
    assert.throws(() => runtime.call("Views.optionalView", { then() {} }),
      /requires a synchronously lowered value/);
    assert.equal(runtime.call("Views.optionalView", object), object);
    const array = [object];
    assert.equal(runtime.call("Views.array", array), array);
    assert.equal(runtime.call("Views.arrayFirst", array), object);
    assert.equal(runtime.call("Views.nullable", null), null);
    assert.equal(runtime.call("Views.nullable", object), object);
    assert.equal(runtime.call("Views.object", object), object);
    assert.deepEqual(runtime.call("Views.castStringInDom", "text"), { kind: "some", value: "text" });
    assert.deepEqual(runtime.call("Views.castStringInDom", object), { kind: "none" });
    assert.equal(runtime.call("Views.retain", 42n), 42n);
    assert.throws(() => runtime.call("Views.echoView", promise), /requires a synchronously lowered value/);
    assert.equal(runtime.call("Views.echoView", object), object);
  } finally { runtime.dispose(); }

  const rejected = project.build(["InvalidViews"]);
  assert.notEqual(rejected.status, 0);
  const diagnostics = rejected.stderr + rejected.stdout;
  for (const pattern of [
    /ViewClass.*JavaScript interfaces cannot be typeclasses/,
    /TooMany.*exactly one runtime-relevant object field/,
    /WrongField.*runtime field must have type Lean.Vir.JsHandle/,
    /Refined.*Prop refinement fields are unsupported/,
    /Recursive.*expected a non-recursive structure/,
    /SumView.*expected a structure with one constructor/,
    /WrapsUntagged.*runtime field must have type Lean.Vir.JsHandle/,
    /StoresParameter.*runtime field must have type Lean.Vir.JsHandle/,
    /StoresAlongsideHandle.*exactly one runtime-relevant object field/,
    /HigherView.*must be in Type 0/,
    /EarlyView.*EarlyView\.mk.*has replacement implementation.*replaceEarly/,
    /nominalBox.*reserved JavaScript target `js\.leanRef` requires .*`Lean\.Vir\.JSL`/,
    /nominalUnbox.*reserved JavaScript target `js\.leanRef\.value` requires .*`Lean\.Vir\.JSL`/,
    /optionalBox.*reserved JavaScript target `js\.leanRef` requires .*`Lean\.Vir\.JSL`/,
    /optionalUnbox.*reserved JavaScript target `js\.leanRef\.value` requires .*`Lean\.Vir\.JSL`/,
    /invalid .+ declaration `bare`/,
    /invalid .+ declaration `dictionary`/,
    /a declaration with a registered library adapter cannot use @\[vir_js_interface\]/,
    /library adapters cannot replace primitive, reference or callable boundaries/,
  ]) {
    assert.match(diagnostics, pattern);
  }

  const lateAdmission = project.build(["LateAdmission"]);
  assert.notEqual(lateAdmission.status, 0);
  assert.match(lateAdmission.stderr + lateAdmission.stdout,
    /lateImport.*Right\.mk.*has replacement implementation.*replaceRight/);
  assert.match(lateAdmission.stderr + lateAdmission.stdout,
    /lateDiamondImport.*LateRight\.mk.*has replacement implementation.*replaceLateRight/);

  const lateBuilt = project.build(["LateClient"]);
  assert.equal(lateBuilt.status, 0, lateBuilt.stderr + lateBuilt.stdout);
  for (const [exportName, pattern] of [
    ["diamondEcho", /Right\.mk.*has replacement implementation.*replaceRight/],
    ["lateDiamondEcho", /LateRight\.mk.*has replacement implementation.*replaceLateRight/],
    ["callHidden", /Hidden\.mk.*has replacement implementation.*replaceHidden/],
  ]) {
    const output = join(directory, `${exportName}.irpkg`);
    const latePackage = project.runVirIrpkg([
      output, join(directory, `${exportName}.report.md`), "--target-module", "LateClient", exportName,
    ]);
    assert.notEqual(latePackage.status, 0);
    assert.match(latePackage.stderr + latePackage.stdout, pattern);
    await assert.rejects(readFile(output), { code: "ENOENT" });
  }
  console.log("JS interface views: nominal layouts, imported diamond, callbacks and resource kinds passed");
} finally {
  await rm(directory, { recursive: true, force: true });
}
