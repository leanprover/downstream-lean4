/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { loadBindingConfig } from "../../scripts/bindings/binding-config.mjs";
import { checkAncestorMethods, planNominalViews, renderNominalViews } from "../../scripts/bindings/nominal-views.mjs";
import { generateLeanBindings } from "../../scripts/bindings/typescript-to-lean.mjs";

const browserConfig = new URL("../../Vir/Browser.bindings.json", import.meta.url);
const config = await loadBindingConfig(browserConfig.pathname);
const { views } = await planNominalViews(config);
const byName = new Map(views.map(view => [view.name, view]));

test("nominal views keep mixins and coerce through the constructor parent", () => {
  const html = byName.get("HTMLElement");
  assert.equal(html.direct[0].name, "Element");
  assert.ok(html.direct.some(view => view.name === "ElementCSSInlineStyle"));
  const printed = renderNominalViews({ views: [html, byName.get("Timeout")] });
  assert.match(printed, /instance : CoeOut HTMLElement Element/);
  assert.match(printed, /instance : Lean\.Vir\.Js\.Extends HTMLElement Element :=/);
  assert.doesNotMatch(printed, /CoeOut HTMLElement ElementCSSInlineStyle|CoeOut Timeout/);
  assert.match(printed, /structure Timeout where\s+private mk ::\s+handle : Lean.Vir.JsHandle/);
});

test("every object view has one coercion through its class parent or ObjectRef", () => {
  for (const view of views.filter(view => !view.standalone)) {
    const parent = view.coercionParent?.name ?? "Lean.Vir.Js.ObjectRef";
    const printed = renderNominalViews({ views: [view] });
    assert.ok(printed.includes(`instance : CoeOut ${view.name} ${parent} where`));
    assert.equal(printed.match(/instance : CoeOut/g)?.length, 1);
  }
});

test("named constructor types identify ArrayBuffer's primary coercion", async () => {
  const jsConfig = await loadBindingConfig(new URL("../../Vir/Js.bindings.json", import.meta.url).pathname);
  const buffers = await planNominalViews(jsConfig);
  assert.match(renderNominalViews(buffers), /instance : CoeOut ArrayBuffer Lean\.Vir\.Js\.ObjectRef/);
});

test("mixed named and inline constructors make a primary parent ambiguous", async () => {
  const directory = await mkdtemp(join(tmpdir(), "vir-nominal-constructors-"));
  try {
    const declarations = join(directory, "constructors.d.ts");
    await writeFile(declarations, `
interface Named {}
interface Inline {}
interface NamedConstructor { readonly prototype: Named; new(): Named }
declare var Named: NamedConstructor;
declare var Inline: { readonly prototype: Inline; new(): Inline };
interface Child extends Named, Inline {}
`);
    await assert.rejects(planNominalViews({
      roots: [{ upstream: { declarations: [declarations] } }],
      generation: { resources: {}, views: { objects: ["Child"] } },
    }), /Child has multiple TypeScript constructor parents: Named, Inline/);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("the generator rejects a method hiding an ancestor method", () => {
  function method(namespace, name) {
    return { lean: { namespace, name }, receiver: { kind: "argument" }, arguments: [] };
  }
  assert.throws(() => checkAncestorMethods(views, [
    method("DOMNode", "replace"),
    method("HTMLElement", "replace"),
  ]), /HTMLElement inherits overlapping method replace/);
  assert.doesNotThrow(() => checkAncestorMethods(views, [
    method("DOMNode", "replace"),
    method("HTMLElement", "remove"),
  ]));
});

test("generation rejects a view method hiding a handwritten ancestor wrapper", async () => {
  const directory = await mkdtemp(join(tmpdir(), "vir-nominal-methods-"));
  try {
    const source = JSON.parse(await readFile(browserConfig, "utf8"));
    const root = source.roots.find(root => root.id === "html-element");
    root.mappings.find(mapping => mapping.typescript === "HTMLElement.focus").lean =
      ["Lean.Vir.Browser.HTMLElement.appendChild"];
    const path = join(directory, "Browser.bindings.json");
    await writeFile(path, JSON.stringify(source));
    await assert.rejects(generateLeanBindings(path),
      /HTMLElement inherits overlapping method appendChild from HTMLElement and DOMNode/);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("compact DOM bindings link to the pinned upstream declarations", async () => {
  const dom = await readFile(new URL("../../Vir/Browser/Generated/Dom.lean", import.meta.url), "utf8");
  assert.match(dom, /DOMRectList\.item`\. \[TypeScript\]\(https:\/\/unpkg\.com\/typescript@6\.0\.3\/lib\/lib\.dom\.d\.ts#L\d+\)/);
});

test("brands name a getter on the view's prototype and mixins list their includers", async () => {
  const directory = await mkdtemp(join(tmpdir(), "vir-nominal-brands-"));
  try {
    const declarations = join(directory, "brands.d.ts");
    await writeFile(declarations, `
interface Fit { readonly viewBox: string }
interface Styled { readonly style: string }
interface Base { readonly id: string }
interface Box extends Base, Fit, Styled {
  readonly width: number;
  readonly KIND: 1;
  onresize: () => void;
  resize(): void;
}
interface Other extends Styled { readonly height: number }
interface Hinted { readonly hint: string }
interface Wrapped extends Hinted {}
interface Third extends Wrapped { readonly depth: number }
declare var Third: { readonly prototype: Third; new(): Third };
declare var Base: { readonly prototype: Base; new(): Base };
declare var Box: { readonly prototype: Box; new(): Box };
declare var Other: { readonly prototype: Other; new(): Other };
`);
    const plan = (brands) => planNominalViews({
      roots: [{ upstream: { declarations: [declarations] } }],
      generation: { resources: {}, views: { objects: ["Box", "Other", "Third"], brands } },
    });
    // Own attributes and attributes of included mixins live on the class prototype.
    await plan({ Box: { getter: "width" }, Other: { getter: "height" } });
    await plan({ Box: { getter: "viewBox" } });
    await plan({ Styled: { getter: "style", anyOf: ["Box", "Other"] } });
    // A class includes a mixin through another mixin.
    await plan({ Hinted: { getter: "hint", anyOf: ["Third"] } });
    for (const [brands, message] of [
      [{ Box: { getter: "resize" } }, /Box\.resize is not an attribute/u],
      [{ Box: { getter: "KIND" } }, /Box\.KIND is not an attribute/u],
      [{ Box: { getter: "onresize" } }, /Box\.onresize is not an attribute/u],
      // A base class keeps its attributes on its own prototype.
      [{ Box: { getter: "id" } }, /Box\.id is not an attribute/u],
      [{ Box: { getter: "width", anyOf: ["Box"] } }, /Box is a class and cannot list anyOf/u],
      [{ Styled: { getter: "style", anyOf: ["Box"] } }, /anyOf must list its including classes: Box, Other/u],
      [{ Styled: { getter: "style" } }, /anyOf must list its including classes/u],
      [{ Hinted: { getter: "hint" } }, /anyOf must list its including classes: Third/u],
      [{ Missing: { getter: "width" } }, /brand Missing is not a nominal object view/u],
    ]) {
      await assert.rejects(plan(brands), message);
    }
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});
