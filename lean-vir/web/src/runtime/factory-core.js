/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { asBytes, sha256Hex } from "./vir-codec.js";
import { admitOwnedPackageSet, snapshotPackageBytes } from "./ir-package.js";
import { requireModuleIdentity } from "./module-name.js";

export const IR_PACKAGE_SET_FORMAT = "lean-vir-ir-package-set";
export const IR_PACKAGE_SET_VERSION = 2;
const fetchedPackageSetBrand = Symbol("VIR fetched package set");

export async function fetchIrPackageSet(factory, input) {
  // Capture the same base as fetch before navigation or reuse of the caller's
  // URL can move later member requests. Custom transports still receive strings
  // as supplied, including relative paths.
  const descriptorUrl = input instanceof URL ? new URL(input.href) : input;
  const base = descriptorUrl instanceof URL
    ? descriptorUrl.href
    : new URL(descriptorUrl, globalThis.document?.baseURI ?? globalThis.location?.href ?? "file:///").href;
  const descriptorBytes = await factory.fetchBytes(descriptorUrl);
  const descriptor = parseIrPackageSetDescriptor(descriptorBytes);
  const members = await Promise.all(
    descriptor.packages.map(async (entry) => {
      const url = new URL(entry.path, base);
      const bytes = Uint8Array.from(
        asBytes(
          await factory.fetchBytes(url),
          `IR package-set member ${entry.module}`,
        ),
      );
      if (bytes.byteLength !== entry.byteLength) {
        throw new Error(
          `IR package-set member ${entry.module} has ${bytes.byteLength} bytes; ` +
            `expected ${entry.byteLength}`,
        );
      }
      const actualSha256 = await sha256Hex(bytes);
      if (actualSha256 !== entry.sha256) {
        throw new Error(
          `IR package-set member ${entry.module} checksum mismatch: ` +
            `expected ${entry.sha256}, got ${actualSha256}`,
        );
      }
      return Object.freeze({ ...entry, url, bytes });
    }),
  );
  return Object.freeze({
    [fetchedPackageSetBrand]: true,
    format: descriptor.format,
    version: descriptor.version,
    descriptorUrl,
    members: Object.freeze(members),
  });
}

export async function resolvePackageSetInput(factory, input) {
  let bytes, info = null;
  if (Array.isArray(input)) {
    if (input.length === 0) {
      throw new TypeError(
        "irPackageSet byte input must be a non-empty array ordered dependencies first, root last",
      );
    }
    bytes = snapshotPackageBytes(input);
  } else {
    const fromUrl = typeof input === "string" || input instanceof URL;
    const set = fromUrl ? await factory.fetchIrPackageSet(input) : input;
    bytes = await packageSetMemberBytes(set, { verify: !fromUrl });
    info = runtimePackageSetInfo(set);
  }
  return admitOwnedPackageSet(bytes, info);
}

const packageSetTextDecoder = new TextDecoder();

function parseIrPackageSetDescriptor(bytes) {
  let descriptor;
  try {
    descriptor = JSON.parse(
      packageSetTextDecoder.decode(asBytes(bytes, "IR package-set descriptor")),
    );
  } catch (error) {
    throw new Error(`invalid IR package-set descriptor JSON: ${error.message}`);
  }
  return validateIrPackageSetDescriptor(descriptor);
}

export function validateIrPackageSetDescriptor(descriptor) {
  if (
    descriptor === null ||
    typeof descriptor !== "object" ||
    Array.isArray(descriptor)
  ) {
    throw new Error("IR package-set descriptor must be a JSON object");
  }
  if (descriptor.format !== IR_PACKAGE_SET_FORMAT) {
    throw new Error(
      `unsupported IR package-set descriptor format ${JSON.stringify(descriptor.format)}; ` +
        `expected ${JSON.stringify(IR_PACKAGE_SET_FORMAT)}`,
    );
  }
  if (descriptor.version !== IR_PACKAGE_SET_VERSION) {
    throw new Error(
      `unsupported IR package-set descriptor version ${JSON.stringify(descriptor.version)}; ` +
        `expected ${IR_PACKAGE_SET_VERSION}`,
    );
  }
  if (!Array.isArray(descriptor.packages) || descriptor.packages.length === 0) {
    throw new Error("IR package-set descriptor must list at least one package");
  }
  const modules = new Set();
  const paths = new Set();
  for (const [index, entry] of descriptor.packages.entries()) {
    const label = `IR package-set descriptor entry ${index + 1}`;
    if (entry === null || typeof entry !== "object" || Array.isArray(entry)) {
      throw new Error(`${label} must be an object`);
    }
    requireModuleIdentity(entry.module, label);
    if (modules.has(entry.module)) {
      throw new Error(
        `${label} duplicates module ${JSON.stringify(entry.module)}`,
      );
    }
    modules.add(entry.module);
    if (typeof entry.path !== "string" || entry.path.trim() === "") {
      throw new Error(`${label} has no path`);
    }
    requireNormalizedPackageSetPath(entry.path, label);
    if (paths.has(entry.path)) {
      throw new Error(`${label} duplicates path ${JSON.stringify(entry.path)}`);
    }
    paths.add(entry.path);
    if (!Number.isSafeInteger(entry.byteLength) || entry.byteLength <= 0) {
      throw new Error(`${label}.byteLength must be a positive safe integer`);
    }
    if (
      typeof entry.sha256 !== "string" ||
      !/^[0-9a-f]{64}$/.test(entry.sha256)
    ) {
      throw new Error(`${label}.sha256 must be a lowercase SHA-256 digest`);
    }
    const expectedRole =
      index === descriptor.packages.length - 1 ? "root" : "dependency";
    if (entry.role !== expectedRole) {
      throw new Error(
        `${label} must have role ${JSON.stringify(expectedRole)}, got ${JSON.stringify(entry.role)}`,
      );
    }
  }
  return descriptor;
}

function requireNormalizedPackageSetPath(path, label) {
  const parts = path.split("/");
  if (
    path !== path.trim() ||
    path.startsWith("/") ||
    path.includes("\\") ||
    path.includes(":") ||
    path.includes("?") ||
    path.includes("#") ||
    path.includes("%") ||
    /[\u0000-\u0020\u007f]/u.test(path) ||
    parts.some((part) => part === "" || part === "." || part === "..")
  ) {
    throw new Error(`${label}.path must be a normalized relative path`);
  }
}

async function packageSetMemberBytes(packageSet, { verify = true } = {}) {
  if (
    packageSet === null ||
    typeof packageSet !== "object" ||
    packageSet[fetchedPackageSetBrand] !== true ||
    packageSet.format !== IR_PACKAGE_SET_FORMAT ||
    packageSet.version !== IR_PACKAGE_SET_VERSION ||
    !Array.isArray(packageSet.members) ||
    packageSet.members.length === 0
  ) {
    throw new TypeError("irPackageSet must be a fetched package-set object");
  }
  return Promise.all(
    packageSet.members.map(async (member, index) => {
      if (
        member === null ||
        typeof member !== "object" ||
        member.bytes === undefined
      ) {
        throw new TypeError(`irPackageSet member ${index + 1} has no bytes`);
      }
      // Own the bytes before hashing: caller-visible typed arrays remain mutable
      // while verification and Wasm acquisition await asynchronous work.
      const bytes = Uint8Array.from(
        asBytes(member.bytes, `irPackageSet member ${index + 1}`),
      );
      if (bytes.byteLength !== member.byteLength) {
        throw new Error(
          `irPackageSet member ${index + 1} no longer matches its integrity metadata`,
        );
      }
      if (verify && (await sha256Hex(bytes)) !== member.sha256) {
        throw new Error(
          `irPackageSet member ${index + 1} no longer matches its integrity metadata`,
        );
      }
      return bytes;
    }),
  );
}

export function runtimePackageSetInfo(packageSet) {
  return Object.freeze({
    format: packageSet.format,
    version: packageSet.version,
    descriptorUrl: String(packageSet.descriptorUrl),
    members: Object.freeze(
      packageSet.members.map(({ bytes: _bytes, url, ...member }) =>
        Object.freeze({ ...member, url: String(url) }),
      ),
    ),
  });
}
