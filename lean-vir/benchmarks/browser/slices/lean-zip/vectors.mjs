import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { inflateRawSync } from "node:zlib";

export const VECTOR_KINDS = Object.freeze(["repeated", "structured", "random", "zeros"]);

export function sha256Bytes(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

/**
 * Deterministic input generator matching lean-zip-browser-set-0001
 * (`bench/web/app/protocol.mjs` makeBenchmarkInput).
 */
export function makeBenchmarkInput(kind, size, seed = 0x6c65616e) {
  if (!VECTOR_KINDS.includes(kind)) {
    throw new TypeError(`unknown benchmark input kind: ${kind}`);
  }
  if (!Number.isInteger(size) || size < 0 || size > 4 * 1024 * 1024) {
    throw new TypeError("benchmark input size must be an integer in 0..4194304");
  }
  const output = new Uint8Array(size);
  if (kind === "zeros") return output;
  if (kind === "random") {
    let state = seed >>> 0;
    for (let index = 0; index < size; index += 1) {
      state ^= state << 13;
      state ^= state >>> 17;
      state ^= state << 5;
      output[index] = state >>> 24;
    }
    return output;
  }
  const encoder = new TextEncoder();
  const pattern = encoder.encode(
    kind === "repeated"
      ? "abracadabra abracadabra — lean-zip raw deflate — "
      : '{"id":000000,"kind":"lean-zip","enabled":true,"tags":["wasm","deflate"]}\n',
  );
  for (let offset = 0; offset < size; offset += pattern.byteLength) {
    output.set(
      pattern.subarray(0, Math.min(pattern.byteLength, size - offset)),
      offset,
    );
    if (kind === "structured") {
      let record = Math.floor(offset / pattern.byteLength);
      for (let digit = 0; digit < 6 && offset + 11 - digit < size; digit += 1) {
        output[offset + 11 - digit] = 48 + (record % 10);
        record = Math.floor(record / 10);
      }
    }
  }
  return output;
}

export function verifyIndependentInflate(compressed, expectedInput, label) {
  const inflated = new Uint8Array(inflateRawSync(compressed));
  assert.deepEqual(
    inflated,
    expectedInput,
    `${label}: independent zlib.inflateRawSync did not recover exact input`,
  );
}
