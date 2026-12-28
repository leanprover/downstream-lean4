/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import { encodeDescriptor } from "../../web/src/resources/descriptor.js";

export function packFixture(descriptor, files, encoded = encodeDescriptor(descriptor)) {
  const header = Buffer.from([86, 73, 82, 82, 69, 83, 0, 1, 0, 0, 0, 0]);
  header.writeUInt32LE(encoded.length, 8);
  const payloads = descriptor.files.map(({ path }) => path).sort().map((path) => files.get(path));
  return Buffer.concat([header, encoded, ...payloads]);
}
