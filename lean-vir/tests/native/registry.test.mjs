/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";

import { checkNativeRegistry } from "../../scripts/native/native-externs.mjs";

const shim = { name: "D.run", nameKey: "s44/s72756e/", symbol: "demo_run", params: [{}] };
const constant = { name: "D.c", nameKey: "s44/s63/", symbol: "l_D_c", params: [] };
const generated = {
  name: "D.f", nameKey: "s44/s66/", symbol: "demo_run", params: [{}], generateBoxedWrapper: true,
};
const catalog = [shim, constant, generated];
const source = [
  'X("s44/s72756e/", "demo_run", demo_run___boxed)',
  'X_CONST("s44/s63/", "l_D_c", &l_D_c)',
  'X("s44/s66/", "lp_pkg_D_f", lp_pkg_D_f___boxed)',
].join("\n");

test("registry keeps shim, constant and compiler targets distinct even for shared providers", () => {
  const groups = checkNativeRegistry(catalog, source);
  assert.equal(groups.entries[0].wrapper, "demo_run___boxed");
  assert.equal(groups.constants[0].wrapper, "l_D_c");
  assert.deepEqual(groups.generated, [{
    nameKey: generated.nameKey, leanName: generated.name, symbol: "demo_run", wrapper: "lp_pkg_D_f___boxed",
  }]);
});

test("registry rejects missing, duplicate and inconsistent entries", () => {
  const check = (changed, error) => assert.throws(() => checkNativeRegistry(catalog, changed), error);
  check(source.split("\n").slice(1).join("\n"), /missing native registration for D.run/);
  check(source + "\n" + source, /duplicate registry key/);
  assert.throws(() => checkNativeRegistry([...catalog, shim], source), /duplicate catalog/);
  check(source.replaceAll("lp_pkg_D_f", "demo_run"), /duplicate native target/);
  check(source.replace("lp_pkg_D_f", "demo_run"), /lookup stem/);
  check(source.replace("demo_run", "demo_other"), /shim stem/);
  check(source.replace("&", ""), /constant registration/);
  check(source + '\nX("unexpected", broken)', /malformed native registry row/);
  assert.throws(() => checkNativeRegistry([
    shim, { ...constant, generateBoxedWrapper: true }, generated,
  ], source), /constant registration/);
});
