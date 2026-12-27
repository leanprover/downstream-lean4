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
interface Event { readonly target: string }
interface Mouse extends Event { readonly x: number }
interface Pointer extends Mouse { readonly id: number }
interface Drag extends Mouse { readonly data: string }
interface Progress<T> extends Event { readonly loaded: T }
interface Other { readonly other: string }
interface BaseMap { "click": Pointer; "drag": Drag; "load": Progress<Other>; "blur": Event }
interface MainMap extends BaseMap { "press": Pointer }
interface MouseMap { "press": Mouse }
interface OtherMap { "other": Other }
interface MethodMap { press(): Event }
interface FirstMap extends SecondMap {}
interface SecondMap extends FirstMap {}
interface NamedMap { "constructor": Pointer }
interface NamedMouseMap { "constructor": Mouse }
interface OptionalMap { "press"?: Mouse }
${["Event", "Mouse", "Pointer", "Drag", "Progress", "Other"].map((name) =>
  `declare var ${name}: { readonly prototype: ${name === "Progress" ? "Progress<Other>" : name} };`).join("\n")}
`;

async function withPlan(run) {
  const directory = await mkdtemp(join(tmpdir(), "vir-event-names-"));
  try {
    const file = join(directory, "events.d.ts");
    await writeFile(file, declarations);
    await run((maps, overrides, name = "Names") => planNominalViews({
      roots: [{ upstream: { declarations: [file] } }],
      generation: { resources: {}, views: {
        objects: ["Pointer"], brands: { Mouse: { getter: "x" }, Pointer: { getter: "id" } },
        eventNames: { name, maps, overrides },
      } },
    }));
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
}

test("each event gets its own view or its closest checked base class", async () => {
  await withPlan(async (plan) => {
    const { eventNames } = await plan(["MainMap"]);
    // An event with no checked view below Event is left to the Event default.
    assert.deepEqual(eventNames.events, [
      { event: "click", view: "Pointer" }, { event: "drag", view: "Mouse" }, { event: "press", view: "Pointer" },
    ]);
    const lowered = await plan(["MainMap", "MouseMap"],
      { click: { type: "Mouse" }, drag: { type: "Event" }, press: { type: "Event" } });
    assert.deepEqual(lowered.eventNames.events, [{ event: "click", view: "Mouse" }]);
    assert.match(renderNominalViews(lowered),
      /class Names \(name : _root_\.String\) \(event : outParam Type\)\n\ninstance : Names "click" Mouse := ⟨⟩/u);
  });
});

test("event maps must agree, and an override can only choose a base class", async () => {
  await withPlan(async (plan) => {
    for (const [maps, overrides, message, name] of [
      [["MainMap", "MouseMap"], {}, /event press has several types and needs an override: Pointer, Mouse/u],
      [["MainMap"], { click: { type: "Drag" } }, /event click cannot use Drag in place of Pointer/u],
      [["MouseMap"], { press: { type: "Pointer" } }, /event press cannot use Pointer in place of Mouse/u],
      [["MainMap"], { click: { type: "Pointer" } }, /event click cannot use Pointer in place of Pointer/u],
      [["MainMap"], { missing: { type: "Event" } }, /event missing cannot use Event in place of no declared type/u],
      [["OtherMap"], {}, /event other has type Other, not an Event/u],
      [["MethodMap"], {}, /MethodMap has an unsupported member/u],
      [["OptionalMap"], {}, /OptionalMap has an unsupported member/u],
      [["FirstMap"], {}, /cyclic event map FirstMap/u],
      [["NamedMap", "NamedMouseMap"], {}, /event constructor has several types/u],
      [["Missing"], {}, /event map Missing needs one TypeScript interface/u],
      [["MainMap"], {}, /event names Mouse has the name of a view/u, "Mouse"],
    ]) {
      await assert.rejects(plan(maps, overrides, name), message);
    }
  });
});
