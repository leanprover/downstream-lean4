/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import {
  INTERFACE_MANIFEST_ARTIFACT,
  validateInterfaceManifest,
} from "./interface-manifest.js";
import { asBytes } from "./vir-codec.js";

const textDecoder = new TextDecoder();
const MANIFEST_PREFIX_BYTES = 12; // u64 checksum, u32 JSON length
// Keep this FNV-1a-64 definition aligned with the Lean emitter and C++ decoder.
const FNV64_OFFSET_HIGH = 0xcbf29ce4;
const FNV64_OFFSET_LOW = 0x84222325;
const FNV64_PRIME_LOW = 435;

export const IR_PACKAGE_MAGIC = "lean-vir-ir-package";
export const IR_PACKAGE_VERSION = 14;
export const IR_PACKAGE_SECTION = Object.freeze({
  DECLARATIONS: 1,
  INIT_GLOBALS: 2,
  HOST_IMPORTS: 3,
  EXPORT_SUMMARIES: 4,
  INTERFACE_MANIFEST: 5,
  STRINGS: 6,
  NAMES: 7,
});

const SECTION_NAMES = new Map([
  [IR_PACKAGE_SECTION.DECLARATIONS, "declarations"],
  [IR_PACKAGE_SECTION.INIT_GLOBALS, "initGlobals"],
  [IR_PACKAGE_SECTION.HOST_IMPORTS, "hostImports"],
  [IR_PACKAGE_SECTION.EXPORT_SUMMARIES, "exportSummaries"],
  [IR_PACKAGE_SECTION.INTERFACE_MANIFEST, "interfaceManifest"],
  [IR_PACKAGE_SECTION.STRINGS, "strings"],
  [IR_PACKAGE_SECTION.NAMES, "names"],
]);

const PACKAGE_SET_IDENTITY_FIELDS = Object.freeze([
  "packageFormatVersion",
  "manifestVersion",
  "leanVersion",
  "leanToolchain",
  "leanGithash",
]);

// Copy caller-owned input before the first await. Verified pack views and
// locally decoded widget bytes are already private and skip this step.
export function snapshotPackageBytes(packages) {
  return packages.map((value, index) =>
    Uint8Array.from(asBytes(value, `IR package-set member ${index + 1}`)),
  );
}

// Only an exclusively owned snapshot may carry its root into installation.
// Member validation establishes one Lean revision across the whole set.
export function admitOwnedPackageSet(packages, packageInfo = null) {
  const { bytes, root } = validateIrPackageSetMembers(packages, {
    members: packageInfo?.members ?? null,
  });
  return { packages: bytes, packageInfo, root };
}

/**
 * Parse and bind an ordered package-set byte array to its embedded member
 * identities. Descriptor metadata is optional, but when supplied it must name
 * the exact module and role embedded in each member.
 */
export function validateIrPackageSetMembers(packages, { members = null } = {}) {
  if (!Array.isArray(packages) || packages.length === 0) {
    throw new TypeError(
      "IR package set must be a non-empty array ordered dependencies first, root last",
    );
  }
  if (members !== null) {
    if (!Array.isArray(members) || members.length !== packages.length) {
      throw new Error(
        "IR package-set descriptor metadata must match the package byte array length",
      );
    }
  }

  const bytes = packages.map((value, index) =>
    asBytes(value, `IR package-set member ${index + 1}`),
  );
  let root;
  const manifests = bytes.map((value, index) => {
    try {
      const info = readIrPackageInfo(value);
      if (index === bytes.length - 1) {
        // Keep relative positions, not a view that would retain the whole pack
        // after a prepared program compacts its members for a worker.
        const section = info.package.sections.find(s => s.kind === IR_PACKAGE_SECTION.INTERFACE_MANIFEST);
        root = {
          manifest: info.manifest,
          offset: section.offset + MANIFEST_PREFIX_BYTES,
          length: section.byteLength - MANIFEST_PREFIX_BYTES,
        };
      }
      return info.manifest;
    } catch (error) {
      throw new Error(
        `IR package-set member ${index + 1} is invalid: ${errorMessage(error)}`,
        { cause: error },
      );
    }
  });
  if (packages.length > 1 || members !== null || manifests[0].metadata.packageSetMember != null) {
    const modules = new Set();
    for (let index = 0; index < manifests.length; index += 1) {
      const label = `IR package-set member ${index + 1}`;
      const embedded = manifests[index].metadata.packageSetMember ?? null;
      if (embedded === null) {
        throw new Error(`${label} has no embedded packageSetMember identity`);
      }
      const expectedRole =
        index === packages.length - 1 ? "root" : "dependency";
      if (embedded.role !== expectedRole) {
        throw new Error(
          `${label} embeds role ${JSON.stringify(embedded.role)}; expected ${JSON.stringify(expectedRole)}`,
        );
      }
      if (modules.has(embedded.module)) {
        throw new Error(
          `${label} duplicates embedded module ${JSON.stringify(embedded.module)}`,
        );
      }
      modules.add(embedded.module);

      if (members !== null) {
        const claimed = members[index];
        if (
          claimed === null ||
          typeof claimed !== "object" ||
          Array.isArray(claimed)
        ) {
          throw new Error(`${label} has invalid descriptor metadata`);
        }
        if (claimed.module !== embedded.module) {
          throw new Error(
            `${label} embeds module ${JSON.stringify(embedded.module)}; descriptor claims ${JSON.stringify(claimed.module)}`,
          );
        }
        if (claimed.role !== embedded.role) {
          throw new Error(
            `${label} embeds role ${JSON.stringify(embedded.role)}; descriptor claims ${JSON.stringify(claimed.role)}`,
          );
        }
      }
    }
    validatePackageSetIdentity(manifests);
  }

  return { bytes, manifests, root };
}

export function readIrPackageInfo(input, { path = null } = {}) {
  const bytes = asBytes(input, "IR package bytes");
  const header = readHeader(bytes);
  if (header.magic !== IR_PACKAGE_MAGIC) {
    throw new Error(`invalid IR package magic \`${header.magic}\``);
  }
  if (header.version !== IR_PACKAGE_VERSION) {
    throw new Error(`unsupported IR package version ${header.version} (expected ${IR_PACKAGE_VERSION})`);
  }
  const sections = readSectionDirectory(bytes, header.nextOffset);
  for (const kind of Object.values(IR_PACKAGE_SECTION)) {
    requireSection(sections, kind);
  }
  const manifestSection = requireSection(
    sections,
    IR_PACKAGE_SECTION.INTERFACE_MANIFEST,
  );
  const manifestPayload = bytes.subarray(
    manifestSection.offset,
    manifestSection.offset + manifestSection.byteLength,
  );
  const expectedManifestChecksum = readU64(manifestPayload, 0);
  const manifestString = readString(manifestPayload, 8);
  if (manifestString.nextOffset !== manifestPayload.byteLength) {
    throw new Error("interface manifest section has trailing bytes");
  }
  const manifestBytes = manifestPayload.subarray(MANIFEST_PREFIX_BYTES);
  if (irPackageManifestChecksum(manifestBytes) !== expectedManifestChecksum) {
    throw new Error(
      "IR package interface manifest checksum mismatch",
    );
  }
  let manifest;
  try {
    manifest = JSON.parse(manifestString.value);
  } catch (error) {
    throw new Error(
      `invalid IR package interface manifest JSON: ${errorMessage(error)}`,
    );
  }
  if (manifest?.artifact !== INTERFACE_MANIFEST_ARTIFACT) {
    throw new Error(
      "IR package interface manifest has an invalid artifact marker",
    );
  }
  return {
    path,
    byteLength: bytes.byteLength,
    package: {
      magic: header.magic,
      version: header.version,
      declarationCount: header.declarationCount,
      sections,
    },
    manifest: validateInterfaceManifest(manifest, {
      packageFormatVersion: header.version,
    }),
  };
}

function validatePackageSetIdentity(manifests) {
  const expected = manifests[0].metadata;
  for (const field of PACKAGE_SET_IDENTITY_FIELDS) {
    if (expected[field] === undefined) {
      throw new Error(
        `IR package-set member 1 has no embedded metadata.${field}`,
      );
    }
  }
  for (let index = 1; index < manifests.length; index += 1) {
    const metadata = manifests[index].metadata;
    for (const field of PACKAGE_SET_IDENTITY_FIELDS) {
      if (metadata[field] === undefined) {
        throw new Error(
          `IR package-set member ${index + 1} has no embedded metadata.${field}`,
        );
      }
      if (metadata[field] !== expected[field]) {
        throw new Error(
          `IR package set mixes metadata.${field}: member 1 has ${JSON.stringify(expected[field])}, ` +
            `member ${index + 1} has ${JSON.stringify(metadata[field])}`,
        );
      }
    }
  }
}

function readHeader(bytes) {
  let offset = 0;
  const magic = readString(bytes, offset);
  offset = magic.nextOffset;
  const version = readU32(bytes, offset);
  offset += 4;
  const declarationCount = readU32(bytes, offset);
  offset += 4;
  return { magic: magic.value, version, declarationCount, nextOffset: offset };
}

function readSectionDirectory(bytes, offset) {
  const sectionCount = readU32(bytes, offset);
  offset += 4;
  const remainingEntries = Math.floor((bytes.byteLength - offset) / 12);
  if (sectionCount > remainingEntries) {
    throw new Error(
      `section directory entry count ${sectionCount} exceeds remaining section bytes`,
    );
  }
  const sections = [];
  for (let index = 0; index < sectionCount; index += 1) {
    const kind = readU32(bytes, offset);
    offset += 4;
    if (!SECTION_NAMES.has(kind)) {
      throw new Error(`IR package has unknown section kind ${kind}`);
    }
    const sectionOffset = readU32(bytes, offset);
    offset += 4;
    const byteLength = readU32(bytes, offset);
    offset += 4;
    if (
      sectionOffset > bytes.byteLength ||
      byteLength > bytes.byteLength - sectionOffset
    ) {
      throw new Error(`IR package section ${kind} exceeds package byte length`);
    }
    sections.push({
      kind,
      name: sectionName(kind),
      offset: sectionOffset,
      byteLength,
    });
  }
  validateSectionLayout(sections, offset);
  return sections;
}

function validateSectionLayout(sections, directoryEnd) {
  const ordered = [...sections].sort(
    (left, right) => left.offset - right.offset || left.kind - right.kind,
  );
  let previous = null;
  for (const section of ordered) {
    if (section.offset < directoryEnd) {
      throw new Error(
        `IR package section ${section.name} starts inside the package header or section directory`,
      );
    }
    if (
      previous !== null &&
      section.offset < previous.offset + previous.byteLength
    ) {
      throw new Error(
        `IR package sections ${previous.name} and ${section.name} overlap`,
      );
    }
    previous = section;
  }
}

function requireSection(sections, kind) {
  const matches = sections.filter((section) => section.kind === kind);
  if (matches.length === 0) {
    throw new Error(`IR package is missing section ${sectionName(kind)}`);
  }
  if (matches.length > 1) {
    throw new Error(`IR package has duplicate section ${sectionName(kind)}`);
  }
  return matches[0];
}

function sectionName(kind) {
  return SECTION_NAMES.get(kind) ?? `unknown(${kind})`;
}

function readString(bytes, offset) {
  const byteLength = readU32(bytes, offset);
  const start = offset + 4;
  const end = start + byteLength;
  if (end > bytes.byteLength) {
    throw new Error(
      `string length ${byteLength} exceeds remaining package bytes`,
    );
  }
  return {
    value: textDecoder.decode(bytes.subarray(start, end)),
    byteLength,
    nextOffset: end,
  };
}

function readU32(bytes, offset) {
  if (offset < 0 || offset + 4 > bytes.byteLength) {
    throw new Error("unexpected end of IR package");
  }
  return (
    (bytes[offset] |
      (bytes[offset + 1] << 8) |
      (bytes[offset + 2] << 16) |
      (bytes[offset + 3] << 24)) >>>
    0
  );
}

function readU64(bytes, offset) {
  return (
    BigInt(readU32(bytes, offset)) | (BigInt(readU32(bytes, offset + 4)) << 32n)
  );
}

export function irPackageManifestChecksum(bytes) {
  let high = FNV64_OFFSET_HIGH;
  let low = FNV64_OFFSET_LOW;
  for (let i = 0; i < bytes.length; i++) {
    low ^= bytes[i];
    // The FNV prime is 2^40 + 435. Compute the carry from low * 435
    // in two 16-bit steps, so every intermediate fits in a 32-bit word.
    const bottom = (low & 0xffff) * FNV64_PRIME_LOW;
    const top = (low >>> 16) * FNV64_PRIME_LOW + (bottom >>> 16);
    high = (Math.imul(high, FNV64_PRIME_LOW) + (low << 8) + (top >>> 16)) | 0;
    low = Math.imul(low, FNV64_PRIME_LOW);
  }
  return (BigInt(high >>> 0) << 32n) | BigInt(low >>> 0);
}

function errorMessage(error) {
  return error instanceof Error ? error.message : String(error);
}
