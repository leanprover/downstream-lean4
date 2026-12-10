/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import assert from "node:assert/strict";
import test from "node:test";
import {
  decodeResourcePack, descriptorContentId, encodeDescriptor, sha256Hex,
} from "../../web/src/resources/descriptor.js";
import { packFixture } from "./pack-fixture.mjs";

const files = new Map([
  ["set.json", Buffer.from("{}")],
  ["parts/zero.irpkg", Buffer.alloc(0)],
  ["parts/root.irpkg", Buffer.from([255, 0, 3])],
]);
const descriptor = {
  schemaVersion: 2,
  kind: "program",
  logicalId: "test/λ",
  compatibility: { virVersion: 15, leanRevision: "test-lean" },
  fileEntries: [{ role: "programSet", path: "set.json" }],
  files: await Promise.all(Array.from(files, async ([path, bytes]) => ({
    path, mediaType: "application/octet-stream", byteLength: bytes.length, sha256: await sha256Hex(bytes),
  }))),
};
const pack = packFixture(descriptor, files);
const raw = Buffer.from(encodeDescriptor(descriptor));

test("v1 pack preserves canonical identity and payload boundaries from an offset view", async () => {
  const parsed = await decodeResourcePack(Buffer.concat([Buffer.of(0), pack]).subarray(1));
  assert.equal(parsed.contentId, await descriptorContentId(descriptor));
  assert.deepEqual([...parsed.files.keys()], [...files.keys()].sort());
  for (const [path, bytes] of parsed.files) assert.deepEqual(bytes, files.get(path));
});

for (const [name, corruption, error] of [
  ["magic", (bytes) => { bytes[0] = 0; return bytes; }, /PACK_VERSION/],
  ["version", (bytes) => { bytes[7]++; return bytes; }, /PACK_VERSION/],
  ["header truncation", (bytes) => bytes.subarray(0, 11), /TRUNCATED_PACK/],
  ["descriptor truncation", (bytes) => bytes.subarray(0, 12 + raw.length - 1), /TRUNCATED_PACK/],
  ["payload truncation", (bytes) => bytes.subarray(0, -1), /TRUNCATED_PACK/],
  ["trailing data", (bytes) => Buffer.concat([bytes, Buffer.of(0)]), /TRAILING_PACK_DATA/],
  ["descriptor limit", (bytes) => { bytes.writeUInt32LE(4194305, 8); return bytes; }, /DESCRIPTOR_LIMIT/],
  ["invalid UTF-8", (bytes) => { bytes[12] = 255; return bytes; }, /encoded data/],
  ["changed payload", (bytes) => { bytes[bytes.length - 1] ^= 1; return bytes; }, /resource integrity mismatch: set\.json/],
  ["noncanonical JSON", () => packFixture(descriptor, files, Buffer.concat([Buffer.of(32), raw])), /NONCANONICAL_DESCRIPTOR/],
  ["duplicate descriptor key", () =>
    packFixture(descriptor, files, Buffer.from(`{"schemaVersion":2,${raw.toString().slice(1)}`)), /duplicate JSON key/],
  ["descriptor nesting", () => packFixture(descriptor, files, Buffer.from("[".repeat(17) + "0" + "]".repeat(17))), /nesting limit/],
]) {
  test(`v1 pack rejects ${name}`, async () => {
    await assert.rejects(decodeResourcePack(corruption(Buffer.from(pack))), error);
  });
}
