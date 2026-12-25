/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { planNominalViews, renderNominalViews } from "../../scripts/bindings/nominal-views.mjs";

const declarations = `
interface Element { readonly id: string }
interface Mixin { readonly href: string }
interface Html extends Element { readonly hidden: boolean }
interface Canvas extends Html { readonly width: number }
interface Button extends Mixin, Html { readonly value: string }
interface Loose { readonly name: string }
interface Loop extends Loop { readonly name: string }
interface Both extends Canvas, Button { readonly name: string }
declare var Element: { readonly prototype: Element; new(): Element };
declare var Loose: { readonly prototype: Loose; new(): Loose };
declare var Loop: { readonly prototype: Loop; new(): Loop };
declare var Both: { readonly prototype: Both; new(): Both };
declare var Html: { readonly prototype: Html; new(): Html };
declare var Canvas: { readonly prototype: Canvas; new(): Canvas };
declare var Button: { readonly prototype: Button; new(): Button };
`;
const brands = { Element: { getter: "id" }, Html: { getter: "hidden" }, Canvas: { getter: "width" } };

async function withPlan(map, run) {
  const directory = await mkdtemp(join(tmpdir(), "vir-tag-names-"));
  try {
    const file = join(directory, "tags.d.ts");
    await writeFile(file, declarations + map);
    await run((tagNames, checks = brands) => planNominalViews({
      roots: [{ upstream: { declarations: [file] } }],
      generation: { resources: {}, views: { objects: ["Canvas"], brands: checks, tagNames } },
    }));
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
}

test("each tag gets its own view or its closest checked base class", async () => {
  await withPlan(`interface Tags { "canvas": Canvas; "button": Button; b: Html }`, async (plan) => {
    const { tagNames } = await plan({ Tag: "Tags" });
    assert.deepEqual(tagNames[0].tags, [
      { tag: "canvas", view: "Canvas" }, { tag: "button", view: "Html" }, { tag: "b", view: "Html" },
    ]);
    const printed = renderNominalViews(await plan({ Tag: "Tags" }));
    assert.match(printed, /class Tag \(tag : _root_\.String\) \(view : outParam Type\)/u);
    assert.match(printed, /instance : Tag "canvas" Canvas := ⟨⟩\ninstance : Tag "button" Html := ⟨⟩/u);
    // Without its own native check, a canvas is only known to be an Html.
    const { Canvas: _, ...rest } = brands;
    assert.equal((await plan({ Tag: "Tags" }, rest)).tagNames[0].tags[0].view, "Html");
    await assert.rejects(plan({ Tag: "Tags" }, {}), /tag canvas has no view with a native check/u);
  });
});

test("a tag map must be one plain interface whose elements can be checked", async () => {
  for (const [map, message, name = "Tag"] of [
    ["", /needs one TypeScript interface Tags/u],
    [`interface Tags { "a": Html } interface Tags { "b": Html }`, /needs one TypeScript interface Tags/u],
    [`interface More { "a": Html } interface Tags extends More { "b": Html }`, /with no base/u],
    ["interface Tags {}", /Tags has no tags/u],
    [`interface Tags { "a": Html; a: Canvas }`, /Tags repeats the tag a/u],
    [`interface Tags { "a"?: Html }`, /unsupported member "a"\?: Html/u],
    [`interface Tags { "a": Loose }`, /tag a is not an Element/u],
    [`interface Tags { "a": Loop }`, /cyclic TypeScript class Loop/u],
    [`interface Tags { "a": Both }`, /Both has several base classes: Canvas, Button/u],
    [`interface Tags { "a": Missing }`, /unsupported member "a": Missing/u],
    [`interface Tags { "a": Html | Canvas }`, /unsupported member/u],
    [`interface Tags { [name: string]: Html }`, /unsupported member/u],
    [`interface Tags { "a": Html }`, /tag names Canvas has the name of a view/u, "Canvas"],
  ]) {
    await withPlan(map, async (plan) => assert.rejects(plan({ [name]: "Tags" }), message, map));
  }
});
