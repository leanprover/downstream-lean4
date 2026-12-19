/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import assert from "node:assert/strict";
import test from "node:test";
import {
  INTERFACE_MANIFEST_VERSION,
  validateInterfaceManifest,
} from "../../web/src/runtime/interface-manifest.js";
import { encodeInterfaceManifest } from "../../scripts/packages/irpkg-format.mjs";
import { primitiveBoundary } from "../support/interface-fixtures.mjs";

const nat = () => primitiveBoundary("nat", "bigint");

function manifest() {
  return {
    version: INTERFACE_MANIFEST_VERSION,
    metadata: {},
    codecOperations: [],
    exports: ["a", "b"].map((name, index) => ({
      entry: `${name}.entry`,
      nameKey: index === 0 ? "s61/" : "s62/",
      args: [], result: nat(),
      effect: "pure", startup: false,
    })),
  };
}

function hostImport(slot) {
  return {
    slot,
    name: `Example.host${slot}`,
    nameKey: slot === 0 ? "s4578616d706c65/s686f737430/" : "s4578616d706c65/s686f737431/",
    source: "Example.lean",
    target: `test.host${slot}`,
    boundary: "hostResource",
    arity: 2,
    erasedPrefixArgs: 0,
    args: [{ name: "value", type: nat() }],
    result: nat(),
    effect: "runtime",
  };
}

test("distinct dotted and underscored entries coexist", () => {
  const value = manifest();
  value.exports[0].entry = "Duplicate.entry";
  value.exports[1].entry = "Duplicate_entry";
  assert.deepEqual(validateInterfaceManifest(encodeInterfaceManifest(value)), { ...value, hostImports: [] });
});

test("duplicate entries reject independently of structural identities", () => {
  const value = manifest();
  value.exports[1].entry = value.exports[0].entry;
  assert.throws(() => validateInterfaceManifest(encodeInterfaceManifest(value)), /entry duplicates another interface export/);
});

for (const field of ["id", "jsName"]) {
  for (const spelling of ["legacy", "", undefined]) {
    test(`retired export ${field} rejects even when ${String(spelling)}`, () => {
      const value = manifest();
      value.exports[0][field] = spelling;
      assert.throws(() => validateInterfaceManifest(encodeInterfaceManifest(value)), /is retired; use the full Lean entry name/);
    });
  }
}

test("entry names may be object property names", () => {
  for (const entry of ["constructor", "__proto__", "toString"]) {
    const value = manifest();
    value.exports[0].entry = entry;
    assert.deepEqual(validateInterfaceManifest(encodeInterfaceManifest(value)), { ...value, hostImports: [] });
  }
});

test("host imports use structural identities even when display names coincide", () => {
  const value = manifest();
  value.hostImports = [hostImport(0), hostImport(1)];
  for (const entry of value.hostImports) entry.name = "same display name";
  assert.deepEqual(validateInterfaceManifest(encodeInterfaceManifest(value)), value);
  value.hostImports[1].nameKey = value.hostImports[0].nameKey;
  assert.throws(() => validateInterfaceManifest(encodeInterfaceManifest(value)),
    /nameKey duplicates another host import/);
});

test("name key validation checks each string component as independent UTF-8", () => {
  const value = manifest();
  value.hostImports = [hostImport(0)];
  const wire = encodeInterfaceManifest(value);
  for (const entry of [wire.exports[0], wire.hostImports[0]]) {
    const original = entry.nameKey;
    for (const nameKey of ["s80/", "sff/", "s61/n8/s80/", "s61c3/sa9/", "seda080/", "sf4908080/", "s61c0af/"]) {
      entry.nameKey = nameKey;
      assert.throws(() => validateInterfaceManifest(wire), /nameKey contains invalid UTF-8/, nameKey);
    }
    for (const nameKey of ["s7/", "s7F/", "sgg/", "n01/", "s00", "s6f/n/"]) {
      entry.nameKey = nameKey;
      assert.throws(() => validateInterfaceManifest(wire), /canonical structural Lean name key/, nameKey);
    }
    for (const nameKey of ["", "s/", "s007f/n0/", "s6162/scebb/n42/sf09f8ca0/", "s61c3a9/"]) {
      entry.nameKey = nameKey;
      assert.doesNotThrow(() => validateInterfaceManifest(wire), nameKey);
    }
    entry.nameKey = original;
  }
});
