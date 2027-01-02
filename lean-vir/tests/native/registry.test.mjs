/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";

import { checkNativeRegistry } from "../../scripts/native/native-externs.mjs";

const shim = {
  name: "D.run", nameKey: "s44/s72756e/", symbol: "demo_run", params: [{}],
  lookupStem: "demo_run", lookupTarget: "demo_run___boxed",
};
const constant = {
  name: "D.c", nameKey: "s44/s63/", symbol: "l_D_c", params: [],
  lookupStem: "l_D_c", lookupTarget: "l_D_c",
};
const generated = {
  name: "D.f", nameKey: "s44/s66/", symbol: "demo_run", params: [{}],
  generateBoxedWrapper: true, lookupStem: "lp_pkg_D_f", lookupTarget: "lp_pkg_D_f___boxed",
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
  check(source.replaceAll("demo_run", "demo_other"), /D\.run.*demo_other.*demo_run/);
  check(source.replace("&", ""), /constant registration/);
  check(source + '\nX("unexpected", broken)', /malformed native registry row/);
  assert.throws(() => checkNativeRegistry([
    shim, { ...constant, generateBoxedWrapper: true }, generated,
  ], source), /constant registration/);
});

test("registry rejects swapped compiler adapters even when both call the same provider", () => {
  const other = {
    ...generated, name: "D.g", nameKey: "s44/s67/", lookupStem: "lp_pkg_D_g",
    lookupTarget: "lp_pkg_D_g___boxed",
  };
  const rows = source + '\nX("s44/s67/", "lp_pkg_D_g", lp_pkg_D_g___boxed)';
  const both = [...catalog, other];
  assert.equal(checkNativeRegistry(both, rows).generated.length, 2);
  const swapped = rows.replaceAll(/lp_pkg_D_[fg]/g, (stem) =>
    stem === generated.lookupStem ? other.lookupStem : generated.lookupStem);
  assert.throws(() => checkNativeRegistry(both, swapped), /D\.f.*lp_pkg_D_g.*lp_pkg_D_f/);
});

test("an escaped boxed suffix comes from Lean even for a package-qualified stem", () => {
  const ext = { ...generated, lookupStem: "lp_pkg_D_f__", lookupTarget: "lp_pkg_D_f___00__boxed" };
  const row = `X("${ext.nameKey}", "${ext.lookupStem}", ${ext.lookupTarget})`;
  assert.equal(checkNativeRegistry([ext], row).generated[0].wrapper, ext.lookupTarget);
  assert.throws(() => checkNativeRegistry([ext], row.replace("_00__", "___")), /found target/);
});
