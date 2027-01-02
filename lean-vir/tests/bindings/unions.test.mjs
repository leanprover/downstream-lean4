/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import test from "node:test";
import { leanType } from "../../scripts/bindings/binding-modalities.mjs";
import { planNominalViews, renderNominalViews } from "../../scripts/bindings/nominal-views.mjs";
import { loadGeneratedOperations } from "../../scripts/bindings/typescript-to-lean.mjs";
import { renderStringEnums, unionForShape } from "../../scripts/bindings/unions.mjs";
import { repositoryRoot } from "../../scripts/repository-paths.mjs";

const { config, generation, operations } =
  await loadGeneratedOperations(resolve(repositoryRoot, "Vir/Browser.bindings.json"));

async function withDeclarations(text, run, abiProfile = generation.abiProfile, resources = {}) {
  const directory = await mkdtemp(join(tmpdir(), "vir-unions-"));
  try {
    const declarations = join(directory, "unions.d.ts");
    await writeFile(declarations, text);
    await run((unions, objects = ["Leaf"]) => planNominalViews({
      roots: [{ upstream: { declarations: [declarations] } }],
      generation: {
        namespace: generation.namespace,
        resources: { ...resources, Leaf: { lean: "LeafView", representation: "view", semantics: "preserving", reason: "test" } },
        abiProfile,
        views: { objects, standalone: ["Token"], unions },
      },
    }));
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
}

const declarations = `
interface Leaf { readonly id: string }
interface Unbound {}
type Inner = Leaf | string;
type Outer = Inner | number;
type Loop = Leaf | Loop;
interface Token { id: string }
interface Box {
  mode: boolean | "on-demand";
  other: Leaf | Unbound;
  list: Leaf[] | string;
  empty: "" | boolean;
  single: Leaf;
  clash: "on-demand" | "onDemand" | boolean;
  field: "handle" | boolean;
  untyped;
  over(value: Leaf | string): void;
  over(value: string): void;
  twice(value: Leaf | string): void;
  twice(value: Leaf | number): void;
  token: Leaf | Token;
  lean: "cases-on" | boolean;
  add(...items: (Leaf | string)[]): void;
}
type Word = Leaf | string;
type Other = Leaf | number;
interface Overloads {
  parens(value: (Leaf | string)): void;
  parens(value: string): void;
  alias(value: Word): void;
  alias(value: string): void;
  rest(...value: (Leaf | string)[]): void;
  rest(value: string): void;
  twoParens(value: Leaf | string): void;
  twoParens(value: (Leaf | number)): void;
  twoAliases(value: Leaf | string): void;
  twoAliases(value: Other): void;
  none(value: Leaf): void;
  none(value: string): void;
  field: Leaf | string;
}
interface Overloads { field: string }
`;

test("a union lists the arms of an alias, property or rest parameter", async () => {
  await withDeclarations(declarations, async (plan) => {
    const printed = renderNominalViews(await plan({
      Any3: { declaration: "Outer", arms: ["Leaf", "string", "number"] },
      Mode: { declaration: "Box.mode", arms: ["boolean", "'on-demand'"] },
      Item: { declaration: "Box.add.items", arms: ["string", "Leaf"] },
    }));
    assert.match(printed, /The TypeScript union `Leaf \| string \| number`/u);
    assert.match(printed, /instance : Coe LeafView Any3 where/u);
    assert.match(printed, /instance : Coe Lean\.Vir\.Js\.String Any3 where/u);
    assert.match(printed, /instance : Coe \(Lean\.Vir\.Js Float\) Any3 where/u);
    assert.match(printed, /instance : Coe \(Lean\.Vir\.Js Bool\) Mode where/u);
    assert.match(printed, /def Mode\.onDemand : Mode := .*literal "on-demand"/u);
    assert.match(printed, /def Item\.as\? /u);
    // A coercion mentions the arm's view, so every view comes first.
    assert.ok(printed.indexOf("structure LeafView") < printed.indexOf("instance : Coe"));
  });
});

test("a union rejects arms that differ from TypeScript, unbound arms and unsupported shapes", async () => {
  await withDeclarations(declarations, async (plan) => {
    await assert.rejects(plan({ Any3: { declaration: "Outer", arms: ["Leaf", "string"] } }),
      /union Any3 must list the arms of Outer: Leaf, string, number/u);
    await assert.rejects(plan({ Mode: { declaration: "Box.mode", arms: ["boolean", "string"] } }),
      /union Mode must list the arms of Box\.mode: boolean, 'on-demand'/u);
    await assert.rejects(plan({ Bad: { declaration: "Box.missing", arms: ["Leaf"] } }),
      /union Bad needs one TypeScript declaration Box\.missing, found 0/u);
    await assert.rejects(plan({ Bad: { declaration: "Box.other", arms: ["Leaf", "Unbound"] } }),
      /union Bad arm Unbound has no Lean view/u);
    await assert.rejects(plan({ Bad: { declaration: "Box.list", arms: ["Leaf", "string"] } }),
      /unsupported union arm Leaf\[\]/u);
  });
});

test("a union rejects repeated, shared, missing and unusable arms", async () => {
  await withDeclarations(declarations, async (plan) => {
    // With a plain length check, a repeated arm would hide the missing one.
    await assert.rejects(plan({ Item: { declaration: "Inner", arms: ["Leaf", "Leaf"] } }),
      /union Item lists an arm twice/u);
    await assert.rejects(plan({
      First: { declaration: "Inner", arms: ["Leaf", "string"] },
      Second: { declaration: "Box.add.items", arms: ["string", "Leaf"] },
    }), /unions First and Second have the same arms/u);
    await assert.rejects(plan({ Bad: { declaration: "Loop", arms: ["Leaf", "Loop"] } }),
      /recursive union alias Loop/u);
    await assert.rejects(plan({ Bad: { declaration: "Box.single", arms: ["Leaf"] } }),
      /union Bad: Box\.single is not a union/u);
    assert.match(renderNominalViews(await plan({ Empty: { declaration: "Box.empty", arms: ["''", "boolean"] } })),
      /def Empty\.empty : Empty := .*literal ""\)/u);
    await assert.rejects(plan({ Leaf: { declaration: "Inner", arms: ["Leaf", "string"] } }),
      /union Leaf is also listed as another view/u);
    await assert.rejects(plan({ Bad: { declaration: "Box.clash", arms: ["'on-demand'", "'onDemand'", "boolean"] } }),
      /union Bad literal "onDemand" needs the name onDemand, used by "on-demand"/u);
    await assert.rejects(plan({ Bad: { declaration: "Box.field", arms: ["'handle'", "boolean"] } }),
      /union Bad literal "handle" needs the name handle, used by the view itself/u);
    await assert.rejects(plan({ Bad: { declaration: "Box.untyped", arms: ["Leaf", "string"] } }),
      /Box\.untyped has no TypeScript type/u);
    // Another overload may take one arm, but two unions are ambiguous.
    await plan({ Over: { declaration: "Box.over.value", arms: ["Leaf", "string"] } });
    await assert.rejects(plan({ Bad: { declaration: "Box.twice.value", arms: ["Leaf", "string"] } }),
      /union Bad needs one TypeScript declaration Box\.twice\.value, found 2/u);
    for (const member of ["parens", "alias", "rest"]) {
      await plan({ Over: { declaration: `Overloads.${member}.value`, arms: ["Leaf", "string"] } });
    }
    for (const member of ["twoParens", "twoAliases", "none"]) {
      await assert.rejects(plan({ Bad: { declaration: `Overloads.${member}.value`, arms: ["Leaf", "string"] } }),
        /union Bad needs one TypeScript declaration Overloads\.\w+\.value, found 2/u, member);
    }
    // Only methods have overloads.
    await assert.rejects(plan({ Bad: { declaration: "Overloads.field", arms: ["Leaf", "string"] } }),
      /union Bad needs one TypeScript declaration Overloads\.field, found 2/u);
    await assert.rejects(plan({ Token: { declaration: "Inner", arms: ["Leaf", "string"] } }),
      /union Token is also listed as another view/u);
    await assert.rejects(plan({ "Bad.Name": { declaration: "Inner", arms: ["Leaf", "string"] } }),
      /Bad\.Name.*not a supported Lean identifier/u);
    // A standalone view is not the interface of the same name.
    await assert.rejects(plan({ Bad: { declaration: "Box.token", arms: ["Leaf", "Token"] } }),
      /union Bad arm Token has no Lean view/u);
    // These literals need the names of declarations Lean makes for the view.
    await assert.rejects(plan({ Bad: { declaration: "Box.lean", arms: ["'cases-on'", "boolean"] } }),
      /union Bad literal "cases-on" needs the name casesOn, used by the view itself/u);
  });
  const { number: _, ...types } = generation.abiProfile.types;
  await withDeclarations(declarations, async (plan) => {
    await assert.rejects(plan({ Any3: { declaration: "Outer", arms: ["Leaf", "string", "number"] } }),
      /union Any3 arm number has no type in generation\.abiProfile/u);
  }, { ...generation.abiProfile, types });
  await withDeclarations(declarations, async (plan) => {
    await assert.rejects(plan({ Item: { declaration: "Inner", arms: ["Leaf", "string"] } }),
      /union Item needs a view of the same name in generation\.resources/u);
  }, generation.abiProfile, { Item: { lean: "Renamed", representation: "view", semantics: "preserving", reason: "test" } });
});

test("a union name and its arms each mean one TypeScript type", async () => {
  const item = { Item: { declaration: "Choice", arms: ["Leaf", "string"] } };
  const mode = { Mode: { declaration: "Choice", arms: ["Leaf", "string"] } };
  const base = "interface Leaf { id: string }\ntype Choice = Leaf | string;\n";
  // `Leaf | string` in these members is not the union `Choice`.
  for (const generic of [
    "interface Box<Leaf extends number> { value: Leaf | string }",
    "interface Box { set<Leaf>(value: Leaf | string): void }",
    "type Hidden<Leaf = number> = Leaf | string;",
  ]) {
    await withDeclarations(base + generic, (plan) => assert.rejects(plan(item),
      /union Item: Leaf is also a TypeScript type parameter/u));
  }
  // Not even while expanding: `Label` is the parameter here, not the alias.
  await withDeclarations(`interface Leaf { id: string }
    type Label = string;
    type Choice<Label = number> = Leaf | Label;`, (plan) => assert.rejects(plan(item),
    /union arm Label is also a TypeScript type parameter/u));
  // A member typed `Mode`, or an interface that extends it, means the other type.
  for (const other of ["type Mode = boolean | number;", "interface Mode { id: string }",
    "declare namespace Types { type Code = number | boolean } import Mode = Types.Code;",
    "import { Code as Mode } from './types';", "import Mode from './types';", "import * as Mode from './types';"]) {
    await withDeclarations(base + other, (plan) => assert.rejects(plan(mode),
      /union Mode has the name of another TypeScript type/u));
  }
  await withDeclarations(base, (plan) => plan({ Choice: { declaration: "Choice", arms: ["Leaf", "string"] } }));
  // If `Other` later changes, nothing would compare it with the view it uses.
  const namespace = generation.namespace;
  for (const lean of ["Item", "Browser.Item", "Vir.Browser.Item", `${namespace}.Item`, `_root_.${namespace}.Item`]) {
    await withDeclarations(`${base}type Other = Choice;`, (plan) =>
      assert.rejects(plan(item), /resource Other cannot use the view of union Item/u),
    generation.abiProfile, { Other: { lean, representation: "view", semantics: "preserving", reason: "test" } });
  }
  await withDeclarations(`${base}type Other = Choice;`, (plan) => plan(item),
    generation.abiProfile, { Other: { lean: "Other.Item", representation: "view", semantics: "preserving", reason: "test" } });
  // A base interface never resolves to a standalone view of the same name.
  await withDeclarations(`${base}interface Token { id: string }
    declare var Token: { prototype: Token; new(): Token };
    interface Other extends Token {}`, (plan) =>
    assert.rejects(plan({}, ["Leaf", "Other"]), /Token is a standalone view, not an interface view/u));
});

test("a member finds its union view by the set of its arms", () => {
  const string = { kind: "primitive", name: "string" };
  const leaf = { kind: "ref", id: "Leaf" };
  const unions = { Item: { arms: ["Leaf", "string"] } };
  assert.equal(unionForShape(unions, { options: [string, leaf] }), "Item");
  assert.equal(unionForShape(unions, { options: [leaf, string, leaf] }), "Item");
  assert.equal(unionForShape(unions, { options: [leaf, leaf] }), undefined);
  assert.equal(unionForShape(unions, { options: [leaf] }), undefined);
  assert.equal(unionForShape(unions, { options: [leaf, string, { kind: "array", element: leaf }] }), undefined);
  assert.equal(unionForShape(unions, { options: [string, { kind: "ref", id: "Leaf", args: [string] }] }), undefined);
});

test("a member whose type is a configured union needs no override", () => {
  const primitive = (name) => ({ kind: "primitive", name });
  const ref = (id) => ({ kind: "ref", id });
  assert.equal(leanType({ kind: "union", options: [ref("CanvasPattern"), primitive("string"), ref("CanvasGradient")] },
    generation).lean, "CanvasStyle");
  assert.throws(() => leanType({ kind: "union", options: [primitive("string"), ref("CanvasGradient")] }, generation),
    /unsupported faithful translation/u);
  for (const id of ["browser.canvas2d.getFillStyle", "browser.canvas2d.setStrokeStyleValue", "browser.htmlElement.setHidden"]) {
    const operation = operations.find((item) => item.id === id);
    assert.equal(operation.exception, undefined, id);
    assert.equal(operation.semantics.relation, "preserving", id);
  }
  assert.deepEqual(Object.keys(config.generation.views.unions),
    ["CanvasImageSource", "CanvasStyle", "FormDataValue", "HiddenState", "NodeOrText"]);
});

test("a string enum lists every literal of its alias", async () => {
  const text = `
interface Leaf {}
type Mode = "same-origin" | "omit" | "default";
type Wide = Mode | "extra";
type Mixed = "a" | Leaf;
type Single = "a";
type Clash = "a-b" | "aB";
type Empty = "" | "a";
type EmptyClash = "" | "empty";
type match = "on" | "off";
type Type = "then" | "initialize";
type String = "on" | "a b";
type Elim = "ctor-elim" | "other";
type Own = "Own" | "other";
type _root_ = "a" | "b";
type Repr = "json" | "text";
type BEq = "json" | "text";
type DecidableEq = "json" | "text";
type Inhabited = "json" | "text";
type Escape = "a\\fb" | "other";
type Quote = "a\\"b" | "other";
type Close = "a-/b" | "other";
type Open = "a/-b" | "other";
`;
  const directory = await mkdtemp(join(tmpdir(), "vir-string-enums-"));
  try {
    const declarations = join(directory, "enums.d.ts");
    await writeFile(declarations, text);
    const plan = (stringEnums) => planNominalViews({
      roots: [{ upstream: { declarations: [declarations] } }],
      generation: { namespace: generation.namespace, resources: {}, abiProfile: generation.abiProfile, views: { objects: ["Leaf"], stringEnums } },
    });
    const printed = renderNominalViews(await plan(["Mode", "Wide"]));
    assert.match(printed, /structure «Mode» extends toJs : Lean\.Vir\.Js\.String where\n {2}private mk ::/u);
    assert.match(printed, /def «Mode»\.«sameOrigin» : «Mode» := [^\n]*literal "same-origin"\)\n[^]*?def «Mode»\.«omit» [^]*?def «Mode»\.«default» /u);
    assert.match(printed, /def «Wide»\.«extra» : «Wide» := /u);
    await assert.rejects(plan(["Mixed"]), /string enum Mixed must be a union of string literals: 'a', Leaf/u);
    await assert.rejects(plan(["Single"]), /string enum Single must be a union/u);
    await assert.rejects(plan(["Leaf"]), /string enum Leaf has the name of another view/u);
    await assert.rejects(plan(["Mode", "Mode"]), /string enum Mode has the name of another view/u);
    await assert.rejects(plan(["Missing"]), /string enum Missing needs one TypeScript type alias, found 0/u);
    await assert.rejects(plan(["Clash"]), /literal "aB" needs the name aB, used by "a-b"/u);
    // Lean accepts the output, even for names that are Lean keywords or types.
    const { stringEnums } = await plan(["Repr", "BEq", "DecidableEq", "Inhabited", "Mode", "Wide", "match", "Type", "String"]);
    const source = `structure Lean.Vir.JsHandle where
  text : String
structure Lean.Vir.Js.String where
  handle : Lean.Vir.JsHandle
namespace Lean.Vir
class JsHandleView (α : Type) where
  toHandle : α → JsHandle
  unsafeFromHandle : JsHandle → α
def JsHandleView.unsafeCast [JsHandleView α] [JsHandleView β] (value : α) : β := unsafeFromHandle (toHandle value)
def Js.String.unsafeFromHandle (handle : JsHandle) : Js.String := ⟨handle⟩
instance : JsHandleView Js.String := ⟨Js.String.handle, Js.String.unsafeFromHandle⟩
def JsValue.Internal.literal (text : _root_.String) : Js.String := ⟨⟨text⟩⟩
class Js.Extends (α β : Type) : Prop where
  unsafeIntro ::
end Lean.Vir
namespace Test\n${renderStringEnums(stringEnums).join("\n\n").replaceAll(/^@\[vir_js_interface .*\n/gmu, "")}
example : Mode.sameOrigin.toJs.handle.text = "same-origin" := rfl
example : «Type».«then».toJs.handle.text = "then" := rfl
example : Test.String.aB.toJs.handle.text = "a b" := rfl
example : Mode := .omit
end Test\n`;
    const lean = spawnSync("lean", ["--stdin"], { cwd: repositoryRoot, input: source, encoding: "utf8" });
    assert.equal(lean.status, 0, lean.stdout + lean.stderr);
    await assert.rejects(plan(["Elim"]), /literal "ctor-elim" needs the name ctorElim/u);
    await assert.rejects(plan(["_root_"]), /_root_ is reserved in Lean/u);
    await assert.rejects(plan(["Own"]), /literal "Own" needs the name Own, used by the view itself/u);
    for (const name of ["Escape", "Quote", "Close", "Open"]) {
      await assert.rejects(plan([name]), /has characters that Lean source needs escaped/u, name);
    }
    assert.deepEqual((await plan(["Empty"])).stringEnums[0].literals[0], { value: "", lean: "empty" });
    await assert.rejects(plan(["EmptyClash"]), /literal "empty" needs the name empty, used by ""/u);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

// `BodyInit`, `BlobPart`, and `RequestTarget` in Vir/Browser/Fetch.lean are written by hand,
// so a TypeScript upgrade must not add an arm silently (`headers` accepts only `Headers`).
test("the hand-written fetch argument types cover the TypeScript unions", async () => {
  const text = await readFile(resolve(repositoryRoot, "node_modules/typescript/lib/lib.dom.d.ts"), "utf8");
  const alias = (name) => new RegExp(`^type ${name} = (.*);$`, "mu").exec(text)?.[1];
  assert.equal(alias("BodyInit"), "ReadableStream | XMLHttpRequestBodyInit");
  assert.equal(alias("XMLHttpRequestBodyInit"), "Blob | BufferSource | FormData | URLSearchParams | string");
  assert.equal(alias("BlobPart"), "BufferSource | Blob | string");
  assert.equal(alias("BufferSource"), "ArrayBufferView<ArrayBuffer> | ArrayBuffer");
  assert.equal(alias("RequestInfo"), "Request | string");
});
