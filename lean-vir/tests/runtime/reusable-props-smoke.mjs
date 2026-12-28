/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { createJsValueHostBindings } from "../../web/src/host/vir-js-value-bindings.js";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
import { generateIrPackage, join, readFile } from "./shared.mjs";

const directory = await mkdtemp(join(tmpdir(), "vir-reusable-props-"));
try {
  const packagePath = join(directory, "reusable-props.irpkg");
  await generateIrPackage(
    "ReusableProps",
    new URL("../../fixtures/runtime/ReusableProps.lean", import.meta.url),
    packagePath,
    "marked",
  );

  const providers = createJsValueHostBindings();
  const stringInputs = [];
  const floatInputs = [];
  const runtime = await createVirRuntime({
    wasmBytes: await readFile(new URL("../../web/public/vir-upstream.wasm", import.meta.url)),
    irPackageSet: [await readFile(packagePath)],
    hostBindings: {
      "js.string": value => {
        stringInputs.push(value);
        return providers["js.string"](value);
      },
      "js.float": value => {
        floatInputs.push(value);
        return providers["js.float"](value);
      },
    },
  });

  const inheritedWrites = [];
  Object.defineProperty(Object.prototype, "key", {
    configurable: true,
    set(value) { inheritedWrites.push(value); },
  });
  try {
    const count = 512;
    const props = runtime.call("Vir.Fixtures.ReusableProps.repeated", BigInt(count));
    assert.ok(Array.isArray(props));
    assert.equal(props.length, count);
    for (let index = 0; index < count; index++) {
      assert.deepEqual(props[index], {
        key: index % 16,
        className: "token",
        "data-index": index % 16,
      });
      assert.deepEqual(Object.getOwnPropertyDescriptor(props[index], "key"), {
        value: index % 16,
        writable: true,
        enumerable: true,
        configurable: true,
      });
    }
    assert.deepEqual(inheritedWrites, [], "own-property writes must bypass inherited setters");
    assert.deepEqual(stringInputs, ["key", "className", "data-index", "token"]);
    assert.deepEqual(floatInputs, Array.from({ length: 16 }, (_, index) => index));
    assert.equal(runtime.call("Vir.Fixtures.ReusableProps.outOfRange"), true);
    assert.deepEqual(floatInputs, [...Array.from({ length: 16 }, (_, index) => index), 0, 1]);
  } finally {
    delete Object.prototype.key;
    runtime.dispose();
  }
} finally {
  await rm(directory, { recursive: true, force: true });
}

console.log("reusable props smoke ok: four string conversions, sixteen cached numbers, 512 objects with 1536 own-property writes");
