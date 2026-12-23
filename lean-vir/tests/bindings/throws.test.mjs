/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { attachThrows } from "../../scripts/bindings/binding-modalities.mjs";
import { loadGeneratedOperations } from "../../scripts/bindings/typescript-to-lean.mjs";

const { config, operations } = await loadGeneratedOperations(
  new URL("../../Vir/Browser.bindings.json", import.meta.url).pathname);
const byTarget = new Map(operations.map((operation) => [operation.host.target, operation]));
const fresh = (target) => structuredClone(byTarget.get(target));

test("each documented failure names an effectful binding and exact error names", () => {
  const entry = { failure: "a SyntaxError", names: ["SyntaxError"] };
  const matches = fresh("browser.element.matches");
  attachThrows([matches], { throws: { "browser.element.matches": entry } });
  assert.deepEqual(matches.throws, entry);
  for (const [target, invalid, message] of [
    ["browser.element.missing", entry, /browser\.element\.missing names no generated operation/u],
    ["browser.element.cast", entry, /documents a cast, which never throws/u],
    ["browser.element.matches", null, /must be an object/u],
    ["browser.element.matches", { names: ["SyntaxError"] }, /must describe its failure/u],
    ["browser.element.matches", { failure: "  ", names: ["SyntaxError"] }, /must describe its failure/u],
    ["browser.element.matches", { failure: "x", names: [] }, /names must list distinct error names/u],
    ["browser.element.matches", { failure: "x", names: ["SyntaxError", "SyntaxError"] }, /names must list distinct error names/u],
    ["browser.element.matches", { failure: "x", names: ["syntax error"] }, /names must list distinct error names/u],
    ["browser.element.matches", { ...entry, effects: "none" }, /unsupported field effects/u],
  ]) {
    const records = byTarget.has(target) ? [fresh(target)] : [];
    assert.throws(() => attachThrows(records, { throws: { [target]: invalid } }), message, target);
  }
  // A throw from a pure import retires the runtime, so no handler sees it.
  const pure = { ...fresh("browser.element.matches"), effect: { id: "pure" } };
  assert.throws(() => attachThrows([pure], { throws: { "browser.element.matches": entry } }),
    /has effect pure, whose throw Lean cannot catch/u);
  assert.throws(() => attachThrows([], { throws: null }), /throws must be an object/u);
});

test("the Lean documentation repeats every documented failure", async () => {
  const families = await Promise.all(["Canvas", "Dom", "Events", "Window", "WebGL"].map((family) =>
    readFile(new URL(`../../Vir/Browser/Generated/${family}.lean`, import.meta.url), "utf8")));
  const lean = families.join("\n");
  assert.match(lean, /Throws a SyntaxError DOMException for an invalid selector\./u);
  const entries = Object.values(config.generation.throws);
  for (const { failure } of entries) assert.ok(lean.includes(`Throws ${failure}.`), failure);
  assert.equal(lean.split(/\bThrows an? [A-Z]/u).length - 1, entries.length);
});
