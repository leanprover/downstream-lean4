/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

export function asBytes(bytes, label) {
  if (bytes instanceof Uint8Array) {
    return bytes;
  }
  if (bytes instanceof ArrayBuffer) {
    return new Uint8Array(bytes);
  }
  if (ArrayBuffer.isView(bytes)) {
    return new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  }
  throw new Error(`${label} must be an ArrayBuffer or Uint8Array`);
}

const encoder = new TextEncoder();

export class BinaryWriter {
  bytes = new Uint8Array(256);
  view = new DataView(this.bytes.buffer);
  length = 0;

  reserve(count) {
    const required = this.length + count;
    if (required <= this.bytes.length) return;
    const grown = new Uint8Array(Math.max(required, this.bytes.length * 2));
    grown.set(this.bytes.subarray(0, this.length));
    this.bytes = grown;
    this.view = new DataView(grown.buffer);
  }

  u8(value) {
    this.reserve(1);
    this.bytes[this.length++] = value;
  }

  u32(value) {
    this.reserve(4);
    this.view.setUint32(this.length, normalizeUint32(value, "u32"), true);
    this.length += 4;
  }

  string(value) {
    if (typeof value !== "string") throw new TypeError("BinaryWriter.string expects a string");
    // At most three UTF-8 bytes per UTF-16 code unit. Leave space for
    // the actual encoded length and write the text directly after it.
    this.reserve(4 + 3 * value.length);
    const { written } = encoder.encodeInto(value, this.bytes.subarray(this.length + 4));
    this.u32(written);
    this.length += written;
  }

  take() {
    return this.bytes.slice(0, this.length);
  }
}

export function normalizeUint32(value, label) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
    throw new Error(`${label} must be an integer in 0..4294967295`);
  }
  return value >>> 0;
}

export function requireSha256() {
  const subtle = globalThis.crypto?.subtle;
  if (typeof subtle?.digest !== "function") {
    throw new Error(
      "WebCrypto SHA-256 is unavailable; serve resources in a secure context (HTTPS or trusted localhost)",
    );
  }
  return subtle;
}

export async function sha256Hex(bytes) {
  if (!(bytes instanceof Uint8Array)) {
    throw new TypeError("SHA256 input must be a Uint8Array");
  }
  const subtle = requireSha256();
  const digest = new Uint8Array(
    await subtle.digest("SHA-256", bytes),
  );
  return Array.from(digest, (byte) => byte.toString(16).padStart(2, "0")).join(
    "",
  );
}
