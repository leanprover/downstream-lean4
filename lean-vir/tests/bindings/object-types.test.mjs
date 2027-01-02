/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import ts from "typescript";
import { planObjectTypes, renderObjectTypes } from "../../scripts/bindings/object-types.mjs";

const source = ts.createSourceFile("objects.d.ts", `
type Mode = "a" | "b";
interface Leaf {}
interface Base { mode?: Mode; size: number; }
interface Wide extends Base { on?: boolean; text?: string; leaf?: Leaf; }
interface Review { body?: Leaf | null; gone?: null; }
interface Needed { gone: null; }
interface Generic<T> { value?: T; }
interface Two extends Base, Leaf {}
interface Method { run(): void; }
interface Keyword { in?: string; }
interface Quoted { "data-x"?: string; }
`, ts.ScriptTarget.Latest, true);
const plan = (interfaces, properties, views = { objects: ["Leaf"], stringEnums: ["Mode"] }) => planObjectTypes({
  abiProfile: { types: { boolean: { lean: "Bool" }, number: { lean: "Float" }, string: { lean: "Js.String" } } },
  views, objects: { interfaces, properties },
}, [source]);

test("an object type has the properties of its interface", () => {
  assert.equal(renderObjectTypes(plan(["Base", "Wide"])), `/-- TypeScript's \`Base\`. Create one with \`js%{ ... }\`. -/
js_object Base where
  mode? : Mode
  size : Float

/-- TypeScript's \`Wide\`. Create one with \`js%{ ... }\`. -/
js_object Wide extends Base where
  on? : Bool
  text? : Js.String
  leaf? : Leaf`);
});

test("a type that VIR does not map needs a review", () => {
  const body = { typescript: "Leaf | null", type: "Leaf", reason: "test" };
  const gone = { typescript: "null", omit: true, reason: "test" };
  assert.throws(() => plan(["Review"]), /Review\.body needs a reviewed type for Leaf \| null/u);
  assert.throws(() => plan(["Review"], { "Review.body": body }), /Review\.gone needs a reviewed type for null/u);
  assert.deepEqual(plan(["Review"], { "Review.body": body, "Review.gone": gone }).objects[0].properties,
    [{ name: "body", optional: true, type: "Leaf" }]);
  assert.throws(() => plan(["Base"], undefined, { objects: [] }), /Base\.mode needs a reviewed type for Mode/u);
  assert.throws(() => plan(["Base"], { "Base.size": { typescript: "number", type: "Float", reason: "test" } }), /does not need a reviewed type/u);
  assert.throws(() => plan(["Base"], { "Base.other": gone }), /reviewed object properties do not exist: Base\.other/u);
  assert.throws(() => plan(["Needed"], { "Needed.gone": gone }), /Needed\.gone is required, so it cannot be omitted/u);
  for (const changed of [body, gone]) {
    assert.throws(() => plan(["Review"], { "Review.body": body, "Review.gone": gone, [changed === body ? "Review.body" : "Review.gone"]: { ...changed, typescript: "number" } }),
      /was reviewed as number, but TypeScript now has (Leaf \| null|null)/u);
  }
});

test("a property named like a Lean keyword is quoted", () => {
  assert.match(renderObjectTypes(plan(["Keyword"])), /^ {2}«in»\? : Js\.String$/mu);
});

test("an interface that js_object cannot express is refused", () => {
  assert.throws(() => plan(["Base", "Base"]), /listed twice/u);
  assert.throws(() => plan(["Missing"]), /has no TypeScript interface/u);
  assert.throws(() => plan(["Wide"]), /Wide must come after its parent Base/u);
  assert.throws(() => plan(["Generic"]), /has type parameters/u);
  assert.throws(() => plan(["Base", "Two"]), /has several parents: Base, Leaf/u);
  assert.throws(() => plan(["Method"]), /unsupported member: run\(\): void/u);
  assert.throws(() => plan(["Quoted"]), /unsupported member: "data-x"\?: string/u);
});
