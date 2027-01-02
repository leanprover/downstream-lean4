/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { sha256Hex } from "../runtime/vir-codec.js";
export { requireSha256, sha256Hex } from "../runtime/vir-codec.js";

// Browser-side counterpart of Vir.Resources.Validate's v2 descriptor rules.
// Wire readers use the bounded JSON preflight before descriptor validation.

const textEncoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true });
const MAX_FILES = 4096;
const MAX_PAYLOAD_BYTES = 512 * 1024 * 1024;
const MAX_DESCRIPTOR_BYTES = 4 * 1024 * 1024;
const MAX_METADATA_BYTES = 4096;
const PACK_MAGIC = [86, 73, 82, 82, 69, 83, 0, 1];
const PACK_HEADER_BYTES = 12;
export const RESOURCE_PACK_LIMIT = MAX_PAYLOAD_BYTES + MAX_DESCRIPTOR_BYTES + PACK_HEADER_BYTES;
const DOMAIN_PREFIX = textEncoder.encode("vir-resource-bundle-v2\n");

const descriptorKeys = [
  "schemaVersion",
  "logicalId",
  "kind",
  "compatibility",
  "files",
  "fileEntries",
];
const compatibilityKeys = [
  "leanRevision",
  "virVersion",
];
const fileKeys = ["path", "mediaType", "byteLength", "sha256"];
const entryKeys = ["role", "path"];
const hex64 = /^[0-9a-f]{64}$/;
const pathPart = /^[A-Za-z0-9._-]+$/;

// Only this private boundary constructs a normalized descriptor and its encoding.
// Public entry points keep validating arbitrary caller-owned input.
function prepareDescriptor(value) {
  const descriptor = requireObject(value, "INVALID_DESCRIPTOR");
  requireExactKeys(descriptor, descriptorKeys, "INVALID_DESCRIPTOR");

  const schemaVersion = requireSafeInteger(
    descriptor.schemaVersion,
    "SCHEMA_VERSION",
  );
  if (schemaVersion !== 2) fail("SCHEMA_VERSION");
  const logicalId = metadata(descriptor.logicalId, "INVALID_METADATA");
  if (descriptor.kind !== "runtime" && descriptor.kind !== "program") {
    fail("INVALID_KIND");
  }

  const compatibility = requireObject(
    descriptor.compatibility,
    "INVALID_COMPATIBILITY",
  );
  requireExactKeys(compatibility, compatibilityKeys, "INVALID_COMPATIBILITY");
  const normalizedCompatibility = {
    leanRevision: metadata(compatibility.leanRevision, "INVALID_METADATA"),
    virVersion: version(compatibility.virVersion),
  };

  const files = requireArray(descriptor.files, "INVALID_FILES");
  if (files.length > MAX_FILES) fail("TOO_MANY_FILES");
  let totalBytes = 0;
  const normalizedFiles = files.map((file) => {
    const item = requireObject(file, "INVALID_FILE");
    requireExactKeys(item, fileKeys, "INVALID_FILE");
    const path = requirePath(item.path);
    const byteLength = requireSafeInteger(item.byteLength, "INVALID_LENGTH");
    const mediaType = metadata(item.mediaType, "INVALID_METADATA");
    if (typeof item.sha256 !== "string" || !hex64.test(item.sha256)) {
      fail("INVALID_HASH");
    }
    totalBytes += byteLength;
    if (totalBytes > MAX_PAYLOAD_BYTES) fail("PAYLOAD_LIMIT");
    return { path, mediaType, byteLength, sha256: item.sha256 };
  });
  checkPaths(normalizedFiles.map((file) => file.path));

  const fileEntries = normalizeEntries(descriptor.fileEntries, normalizedFiles);
  const requiredRoles =
    descriptor.kind === "runtime" ? ["runtimeModule", "wasm"] : ["programSet"];
  for (const role of requiredRoles) {
    if (!fileEntries.some((entry) => entry.role === role)) fail("MISSING_ROLE");
  }

  const normalized = {
    schemaVersion,
    logicalId,
    kind: descriptor.kind,
    compatibility: normalizedCompatibility,
    files: normalizedFiles.sort((a, b) => compareUtf8(a.path, b.path)),
    fileEntries: fileEntries.sort((a, b) => compareUtf8(a.role, b.role)),
  };
  const encoded = encodeCanonical(normalized);
  if (encoded.byteLength > MAX_DESCRIPTOR_BYTES) {
    fail("DESCRIPTOR_LIMIT");
  }
  return { descriptor: normalized, encoded };
}

export function validateDescriptor(value) {
  return prepareDescriptor(value).descriptor;
}

export function encodeDescriptor(value) {
  return prepareDescriptor(value).encoded;
}

export async function descriptorContentId(value) {
  return encodedContentId(encodeDescriptor(value));
}

async function encodedContentId(encoded) {
  const input = new Uint8Array(DOMAIN_PREFIX.byteLength + encoded.byteLength);
  input.set(DOMAIN_PREFIX);
  input.set(encoded, DOMAIN_PREFIX.byteLength);
  return sha256Hex(input);
}

export async function validateEnvelope(value) {
  const envelope = requireObject(value, "INVALID_ENVELOPE");
  requireExactKeys(envelope, ["contentId", "descriptor"], "INVALID_ENVELOPE");
  if (typeof envelope.contentId !== "string") fail("CONTENT_ID_MISMATCH");
  const contentId = envelope.contentId;
  const { descriptor, encoded } = prepareDescriptor(envelope.descriptor);
  if (contentId !== (await encodedContentId(encoded))) {
    fail("CONTENT_ID_MISMATCH");
  }
  return { contentId, descriptor };
}

// Reject duplicates before JSON.parse discards them. This is a bounded lexical
// preflight, not a second JSON grammar: JSON.parse still checks complete syntax.
export function parseJson(bytes, label, limit) {
  if (bytes.length > limit)
    throw new Error(`${label}: JSON too large`);
  const text = decoder.decode(bytes);
  const stack = [];
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (ch === '"') {
      const start = i;
      for (i++; i < text.length; i++) {
        if (text[i] === "\\") i++;
        else if (text[i] === '"') break;
      }
      const frame = stack.at(-1);
      if (frame?.key) {
        const key = JSON.parse(text.slice(start, i + 1));
        if (frame.keys.has(key))
          throw new Error(`${label}: duplicate JSON key ${key}`);
        frame.keys.add(key);
        frame.key = false;
      }
    } else if (ch === "{" || ch === "[") {
      stack.push(ch === "{" ? { keys: new Set(), key: true } : null);
      if (stack.length > 16) throw new Error(`${label}: JSON nesting limit`);
    } else if (ch === "}" || ch === "]") stack.pop();
    else if (ch === "," && stack.at(-1)) stack.at(-1).key = true;
  }
  return JSON.parse(text);
}

// Normalization guarantees each required role names exactly one existing file.
export function requiredResourceFile(descriptor, role) {
  const { path } = descriptor.fileEntries.find(entry => entry.role === role);
  return descriptor.files.find(file => file.path === path);
}

export function runtimeWasmFile(descriptor) {
  const file = requiredResourceFile(descriptor, "wasm");
  if (file.mediaType !== "application/wasm") throw new Error("Expected VIR Wasm payload");
  return file;
}

export async function verifyResourceFile(bytes, info) {
  if (bytes.length !== info.byteLength || (await sha256Hex(bytes)) !== info.sha256)
    throw new Error(`resource integrity mismatch: ${info.path}`);
}

function packDescriptorEnd(bytes) {
  if (bytes.length < PACK_HEADER_BYTES) fail("TRUNCATED_PACK");
  if (!PACK_MAGIC.every((byte, index) => byte === bytes[index])) fail("PACK_VERSION");
  const descriptorLength = new DataView(bytes.buffer, bytes.byteOffset, PACK_HEADER_BYTES).getUint32(8, true);
  if (descriptorLength > MAX_DESCRIPTOR_BYTES) fail("DESCRIPTOR_LIMIT");
  return PACK_HEADER_BYTES + descriptorLength;
}

function readPackDescriptor(bytes) {
  const descriptorEnd = packDescriptorEnd(bytes);
  if (descriptorEnd > bytes.length) fail("TRUNCATED_PACK");

  const raw = bytes.subarray(PACK_HEADER_BYTES, descriptorEnd);
  const { descriptor, encoded } = prepareDescriptor(parseJson(raw, "resource pack descriptor", MAX_DESCRIPTOR_BYTES));
  if (raw.length !== encoded.length || !raw.every((byte, index) => byte === encoded[index]))
    fail("NONCANONICAL_DESCRIPTOR");

  const expectedSize = descriptor.files.reduce((end, info) => end + info.byteLength, descriptorEnd);
  return { descriptor, encoded, descriptorEnd, expectedSize };
}

// Inspect only the bounded prefix for scheduling. The complete pack decoder
// remains authoritative for framing errors, byte counts and payload digests.
export function watchPackDescriptor(ready) {
  let needed = PACK_HEADER_BYTES;
  return (chunks, size) => {
    if (size < needed) return;
    function prefix(length) {
      if (chunks[0].length >= length) return chunks[0].subarray(0, length);
      const bytes = new Uint8Array(length);
      let offset = 0;
      for (const chunk of chunks) {
        bytes.set(chunk.subarray(0, length - offset), offset);
        offset += chunk.length;
        if (offset >= length) break;
      }
      return bytes;
    }
    let preview;
    try {
      if (needed === PACK_HEADER_BYTES) needed = packDescriptorEnd(prefix(needed));
      if (size < needed) return;
      preview = readPackDescriptor(prefix(needed));
    } catch {
      // Defer malformed input to the normal integrity check.
      needed = Infinity;
      return;
    }
    needed = Infinity;
    if (size < preview.expectedSize && preview.descriptor.kind === "program")
      ready(preview.descriptor);
  };
}

// The v1 pack contains its canonical descriptor and concatenated payloads.
// As in Lean's decoder, the descriptor determines the content identity.
export async function decodeResourcePack(bytes, signal) {
  signal?.throwIfAborted();
  if (bytes.length > RESOURCE_PACK_LIMIT) fail("PACK_LIMIT");
  const { descriptor, encoded, descriptorEnd, expectedSize } = readPackDescriptor(bytes);
  if (expectedSize > bytes.length) fail("TRUNCATED_PACK");
  if (expectedSize < bytes.length) fail("TRAILING_PACK_DATA");

  const files = new Map();
  let offset = descriptorEnd;
  for (const info of descriptor.files) {
    signal?.throwIfAborted();
    const file = bytes.subarray(offset, offset + info.byteLength);
    await verifyResourceFile(file, info);
    files.set(info.path, file);
    offset += info.byteLength;
  }
  signal?.throwIfAborted();
  const contentId = await encodedContentId(encoded);
  signal?.throwIfAborted();
  return { contentId, descriptor, files };
}

function normalizeEntries(value, files) {
  const entries = requireArray(value, "INVALID_ENTRIES");
  if (entries.length > MAX_FILES) fail("TOO_MANY_ROLES");
  const normalized = entries.map((entry) => {
    const item = requireObject(entry, "INVALID_ENTRY");
    requireExactKeys(item, entryKeys, "INVALID_ENTRY");
    const role = metadata(item.role, "INVALID_METADATA");
    const path = requireString(item.path, "INVALID_PATH");
    if (!files.some((file) => file.path === path)) fail("ENTRY_NOT_FOUND");
    return { role, path };
  });
  checkUniqueRoles(normalized);
  return normalized;
}

function checkPaths(paths) {
  const folded = new Set();
  for (const path of paths) {
    const lower = path.toLowerCase();
    if (folded.has(lower)) fail("DUPLICATE_PATH");
    folded.add(lower);
  }
  for (const path of paths) {
    const parts = path.toLowerCase().split("/");
    for (let index = 1; index < parts.length; index += 1) {
      if (folded.has(parts.slice(0, index).join("/"))) {
        fail("PATH_PREFIX_CONFLICT");
      }
    }
  }
  // Reject conflicting directory spellings without rewriting either inventory.
  const directories = new Map();
  for (const path of paths) {
    const parts = path.split("/");
    let parent = "";
    for (const part of parts.slice(0, -1)) {
      parent = parent === "" ? part : `${parent}/${part}`;
      const key = parent.toLowerCase();
      const previous = directories.get(key);
      if (previous !== undefined && previous !== parent) {
        fail("DIRECTORY_CASE_CONFLICT");
      }
      directories.set(key, parent);
    }
  }
}

function checkUniqueRoles(entries) {
  const roles = new Set();
  for (const { role } of entries) {
    if (roles.has(role)) fail("DUPLICATE_ROLE");
    roles.add(role);
  }
}

function requirePath(value) {
  const path = requireString(value, "INVALID_PATH");
  if (
    utf8Length(path) > MAX_METADATA_BYTES ||
    path.split("/", 1)[0].toLowerCase() === "bundle.json"
  ) {
    fail("INVALID_PATH");
  }
  for (const part of path.split("/")) {
    if (
      part.length === 0 ||
      part === "." ||
      part === ".." ||
      part.endsWith(".") ||
      !pathPart.test(part) ||
      deviceComponent(part)
    )
      fail("INVALID_PATH");
  }
  return path;
}

function deviceComponent(part) {
  const stem = part.toLowerCase().split(".", 1)[0];
  return (
    ["con", "prn", "aux", "nul"].includes(stem) || /^(com|lpt)[1-9]$/.test(stem)
  );
}

function metadata(value, code) {
  const string = requireString(value, code);
  if (string.length === 0 || utf8Length(string) > MAX_METADATA_BYTES)
    fail(code);
  return string;
}

function version(value) {
  const number = requireSafeInteger(value, "INVALID_VERSION");
  if (number <= 0) fail("INVALID_VERSION");
  return number;
}

function requireSafeInteger(value, code) {
  if (!Number.isSafeInteger(value) || value < 0) fail(code);
  return value;
}

function requireString(value, code) {
  if (typeof value !== "string" || !isScalarString(value)) fail(code);
  return value;
}

function isScalarString(value) {
  for (let index = 0; index < value.length; index += 1) {
    const unit = value.charCodeAt(index);
    if (unit < 0xd800 || unit > 0xdfff) continue;
    if (unit > 0xdbff || index + 1 === value.length) return false;
    const next = value.charCodeAt(index + 1);
    if (next < 0xdc00 || next > 0xdfff) return false;
    index += 1;
  }
  return true;
}

function requireArray(value, code) {
  if (!Array.isArray(value)) fail(code);
  return value;
}

function requireObject(value, code) {
  if (value === null || typeof value !== "object" || Array.isArray(value))
    fail(code);
  return value;
}

function requireExactKeys(value, expected, code) {
  const actual = Object.keys(value);
  if (
    actual.length !== expected.length ||
    expected.some((key) => !Object.hasOwn(value, key))
  ) {
    fail(code);
  }
}

function utf8Length(value) {
  return textEncoder.encode(value).byteLength;
}

function compareUtf8(left, right) {
  const a = textEncoder.encode(left);
  const b = textEncoder.encode(right);
  const length = Math.min(a.length, b.length);
  for (let index = 0; index < length; index += 1) {
    if (a[index] !== b[index]) return a[index] - b[index];
  }
  return a.length - b.length;
}

function encodeCanonical(descriptor) {
  const compatibility = `{\"leanRevision\":${quote(descriptor.compatibility.leanRevision)},\"virVersion\":${descriptor.compatibility.virVersion}}`;
  const entries = descriptor.fileEntries
    .map(
      (entry) =>
        `{\"path\":${quote(entry.path)},\"role\":${quote(entry.role)}}`,
    )
    .join(",");
  const files = descriptor.files
    .map(
      (file) =>
        `{\"byteLength\":${file.byteLength},\"mediaType\":${quote(file.mediaType)},\"path\":${quote(file.path)},\"sha256\":${quote(file.sha256)}}`,
    )
    .join(",");
  return textEncoder.encode(
    `{\"compatibility\":${compatibility},\"fileEntries\":[${entries}],\"files\":[${files}],\"kind\":${quote(descriptor.kind)},\"logicalId\":${quote(descriptor.logicalId)},\"schemaVersion\":${descriptor.schemaVersion}}`,
  );
}

function quote(value) {
  let output = '"';
  for (const scalar of value) {
    const codePoint = scalar.codePointAt(0);
    if (scalar === '"' || scalar === "\\") output += `\\${scalar}`;
    else if (codePoint < 0x20)
      output += `\\u00${codePoint.toString(16).padStart(2, "0")}`;
    else output += scalar;
  }
  return `${output}"`;
}

function fail(code) {
  throw new Error(code);
}
