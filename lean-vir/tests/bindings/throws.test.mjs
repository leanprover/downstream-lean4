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
    ["browser.element.hasBrand", entry, /documents a cast, which never throws/u],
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
  const unknown = { ...pure, effect: { id: "unknown" } };
  assert.throws(() => attachThrows([unknown], { throws: { "browser.element.matches": entry } }),
    /effect must be one of/u);
  assert.throws(() => attachThrows([], { throws: null }), /throws must be an object/u);
});

test("each generated Lean declaration documents its own failures", async () => {
  const families = new Map(await Promise.all(Object.keys(config.generation.families).map(async (family) =>
    [family, await readFile(new URL(`../../Vir/Browser/Generated/${family}.lean`, import.meta.url), "utf8")])));
  const lean = [...families.values()].join("\n");
  assert.match(lean, /Throws a SyntaxError DOMException for an invalid selector\./u);
  for (const [target, { failure }] of Object.entries(config.generation.throws)) {
    const operation = byTarget.get(target);
    const family = Object.entries(config.generation.families)
      .find(([, groups]) => groups.includes(operation.group))?.[0];
    assert.ok(family, `${target} belongs to a generated Lean family`);
    const source = families.get(family);
    const marker = `@[vir_js "${target}"]`;
    const position = source.indexOf(marker);
    assert.notEqual(position, -1, `${target} has a generated Lean declaration`);
    assert.equal(source.indexOf(marker, position + marker.length), -1, `${target} appears once in its generated family`);
    // A generic binding, or one with optional parameters, has private imports,
    // then the public wrapper that calls them.
    const { name } = operation.lean;
    const generic = source.startsWith(`${marker}\nprivate opaque ${name}Raw\n`, position);
    const declaration = generic ? source.indexOf(`@[inline]\ndef ${name}\n`, position) : position;
    assert.notEqual(declaration, -1, `${target} has a public declaration`);
    const commentStart = source.lastIndexOf("/--", declaration);
    const commentEnd = source.indexOf("-/", commentStart);
    assert.ok(commentStart >= 0 && commentEnd > commentStart && commentEnd < declaration,
      `${target} has a documentation comment`);
    assert.equal(source.slice(commentEnd + 2, declaration).trim(), "", `${target} follows its comment`);
    if (generic) {
      assert.ok(commentStart > position, `${target} documents its public wrapper`);
      assert.match(source.slice(declaration).split("\n\n", 1)[0], new RegExp(`:=(?:\\n| do\\n[^]*\\n) +(?:else )?${name}Raw `, "u"),
        `${target} wrapper calls its import`);
    }
    const comment = source.slice(commentStart, commentEnd).replace(/\s+/gu, " ");
    assert.ok(comment.includes(`Throws ${failure}.`), `${target} has its own generated failure note`);
  }
  const entries = Object.values(config.generation.throws);
  assert.equal(lean.split(/\bThrows an? [A-Z]/u).length - 1, entries.length);
});
