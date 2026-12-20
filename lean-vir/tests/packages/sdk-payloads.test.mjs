import assert from "node:assert/strict";
import { join, resolve } from "node:path";
import { test } from "node:test";
import { sdkArchiveEntries, sdkPayloads } from "../../scripts/packages/sdk-payloads.mjs";

test("SDK notices come from the configured Lean checkout", () => {
  const root = resolve("checkout");
  for (const [input, expected] of [
    ["", join(root, "third_party", "lean4-src")],
    ["../alternate lean", resolve(root, "../alternate lean")],
    [resolve("external lean"), resolve("external lean")],
  ]) {
    const payloads = new Map(sdkPayloads(root, { LEAN4_SRC: input }));
    for (const name of ["LICENSE", "LICENSES"]) {
      assert.equal(resolve(root, payloads.get(`lean-${name}`)), join(expected, name));
      assert.ok(sdkArchiveEntries().includes(`lean-vir-sdk/lean-${name}`));
    }
  }
});
