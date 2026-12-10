/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";

async function nameSections(path) {
  const module = new WebAssembly.Module(await readFile(path));
  return WebAssembly.Module.customSections(module, "name");
}

const [dev, release] = process.argv.slice(2);
const names = await nameSections(dev);
assert.equal(names.length, 1, `${dev} must retain the Wasm name section`);
const symbols = Buffer.from(names[0]);
assert.ok(symbols.includes("lean::ir::interpreter") || symbols.includes("4lean2ir11interpreter"),
  `${dev} must include interpreter function names`);
if (release !== undefined) {
  assert.equal((await nameSections(release)).length, 0, `${release} must strip the Wasm name section`);
}
