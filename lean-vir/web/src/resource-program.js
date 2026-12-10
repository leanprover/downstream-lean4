/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { createVirRuntimeFactory } from "./vir-runtime.js";
import { runtimePackageSetInfo } from "./runtime/factory-core.js";
import { creationError, openOwnedProgram } from "./resources/owned-program.js";
import {
  decodeResourcePack, parseJson, RESOURCE_PACK_LIMIT, validateEnvelope, verifyResourceFile,
} from "./resources/descriptor.js";
import { snapshotExpectedExports } from "./resources/program-exports.js";
import { assertResourceCompatibility } from "./resources/compatibility.js";

const manifestLimit = 4 * 1024 * 1024 + 1024;

function requireResourceUrl(value) {
  if (
    !(value instanceof URL) ||
    !["http:", "https:"].includes(value.protocol) ||
    value.origin !== new URL(import.meta.url).origin ||
    value.username ||
    value.password ||
    value.href.includes("?") ||
    value.href.includes("#")
  ) {
    throw new TypeError(
      "resources require explicit same-origin HTTP(S) URLs without credentials, query or fragment",
    );
  }
  return new URL(value.href);
}

async function fetchBounded(url, limit, signal, mediaType = null) {
  const response = await fetch(url, {
    credentials: "omit",
    redirect: "error",
    cache: "default",
    signal,
  });
  if (!response.ok) throw new Error(`resource ${url}: HTTP ${response.status}`);
  const type = response.headers
    .get("content-type")
    ?.split(";")[0]
    .trim()
    .toLowerCase();
  // Static hosts also use this JavaScript response MIME. The declared
  // inventory and its byte/hash checks remain unchanged.
  const javascriptAlias =
    mediaType === "text/javascript" && type === "application/javascript";
  if (mediaType !== null && type !== mediaType && !javascriptAlias) {
    await response.body?.cancel();
    throw new Error(
      `resource ${url}: expected Content-Type ${mediaType}, got ${type}`,
    );
  }
  const length = response.headers.get("content-length");
  const encoding = response.headers.get("content-encoding")?.trim().toLowerCase();
  // Fetch decodes the stream, but Content-Length still describes the wire bytes.
  if ((encoding == null || encoding === "identity") &&
      length !== null && (!/^\d+$/.test(length) || Number(length) > limit)) {
    await response.body?.cancel();
    throw new Error(`resource ${url}: length exceeds ${limit}`);
  }
  if (response.body === null) return new Uint8Array();
  const reader = response.body.getReader();
  let size = 0;
  const chunks = [];
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      size += value.length;
      if (size > limit)
        throw new Error(`resource ${url}: length exceeds ${limit}`);
      chunks.push(value);
    }
  } catch (error) {
    await reader.cancel().catch(() => {});
    throw error;
  } finally {
    reader.releaseLock();
  }
  const bytes = new Uint8Array(size);
  let offset = 0;
  for (const chunk of chunks) {
    bytes.set(chunk, offset);
    offset += chunk.length;
  }
  return bytes;
}

function rolePath(descriptor, role) {
  return descriptor.fileEntries.find((entry) => entry.role === role).path;
}

async function fetchRuntimeManifest(url, signal, perform) {
  const value = await perform("runtime-manifest", async () =>
    parseJson(
      await fetchBounded(url, manifestLimit, signal, "application/json"),
      "resource envelope",
      manifestLimit,
    ),
  );
  const manifest = await perform("integrity", () => validateEnvelope(value), { bundle: "runtime" });
  await perform("runtime-manifest", () => {
    if (manifest.descriptor.kind !== "runtime")
      throw new Error("incorrect resource bundle kind");
  });
  return manifest;
}

async function fetchProgramPack(url, signal, perform) {
  const bytes = await perform("program-pack", () =>
    fetchBounded(url, RESOURCE_PACK_LIMIT, signal),
  );
  const pack = await perform("integrity", () => decodeResourcePack(bytes, signal), { bundle: "program" });
  await perform("program-pack", () => {
    if (pack.descriptor.kind !== "program")
      throw new Error("incorrect resource bundle kind");
  });
  return pack;
}

async function fetchRuntimePayloads({ descriptor }, url, signal, perform) {
  const paths = new Set([rolePath(descriptor, "runtimeModule"), rolePath(descriptor, "wasm")]);
  // Notices stay in the published inventory. Only these two roles are needed
  // to execute the runtime.
  const entries = await Promise.all(descriptor.files.filter((info) => paths.has(info.path)).map(async (info) => {
    const fileUrl = new URL(info.path, url);
    const mime = info.mediaType === "application/wasm" || info.mediaType === "text/javascript"
      ? info.mediaType : null;
    const context = { bundle: "runtime", path: info.path.slice(0, 256) };
    const bytes = await perform("resource-fetch",
      () => fetchBounded(fileUrl, info.byteLength, signal, mime), context);
    await perform("integrity", () => verifyResourceFile(bytes, info), context);
    return [info.path, bytes];
  }));
  return new Map(entries);
}

/**
 * Open one independent Lean program instance. The publisher owns the trusted ESM
 * bootstrap; this function verifies the selected bundle inventories before Lean
 * evaluation. It neither discovers build paths nor starts marked startup hooks.
 */
export async function createProgram(options) {
  if (
    !options ||
    typeof options !== "object" ||
    !Object.hasOwn(options, "runtimeManifestUrl") ||
    !Object.hasOwn(options, "programPackUrl") ||
    Reflect.ownKeys(options).some(
      (key) =>
        ![
          "runtimeManifestUrl",
          "programPackUrl",
          "expectedExports",
          "signal",
          "hostBindings",
          "defaultHostBindings",
          "imports",
        ].includes(key),
    )
  ) {
    throw new TypeError(
      "createProgram expects runtimeManifestUrl, programPackUrl and optional expectedExports, signal or host configuration",
    );
  }
  const signal = options.signal;
  if (signal !== undefined && !(signal instanceof AbortSignal))
    throw new TypeError("signal must be an AbortSignal");
  let expected;
  try {
    expected = snapshotExpectedExports(options.expectedExports);
  } catch (cause) {
    throw creationError("program-validation", cause);
  }
  let runtimeUrl, programUrl;
  try {
    runtimeUrl = requireResourceUrl(options.runtimeManifestUrl);
  } catch (cause) {
    throw creationError("runtime-manifest", cause);
  }
  try {
    programUrl = requireResourceUrl(options.programPackUrl);
  } catch (cause) {
    throw creationError("program-pack", cause);
  }
  const hostOptions = {};
  if (Object.hasOwn(options, "hostBindings"))
    hostOptions.hostBindings = options.hostBindings;
  if (Object.hasOwn(options, "defaultHostBindings"))
    hostOptions.defaultHostBindings = options.defaultHostBindings;
  if (Object.hasOwn(options, "imports"))
    hostOptions.imports = options.imports;
  return openOwnedProgram({
    signal,
    expected,
    initialPhase: "runtime-manifest",
    acquisitionTimeoutMs: 120000,
    async prepare({ signal: acquisitionSignal, perform }) {
      const [engine, program] = await Promise.all([
        fetchRuntimeManifest(runtimeUrl, acquisitionSignal, perform),
        fetchProgramPack(programUrl, acquisitionSignal, perform),
      ]);
      const compatibility = engine.descriptor.compatibility;
      const moduleUrl = new URL(rolePath(engine.descriptor, "runtimeModule"), runtimeUrl);
      await perform("compatibility", () => {
        if (compatibility.virVersion !== program.descriptor.compatibility.virVersion ||
            compatibility.leanRevision !== program.descriptor.compatibility.leanRevision)
          throw new Error("incompatible runtime and program resource bundles");
        assertResourceCompatibility(compatibility);
        if (engine.descriptor.logicalId === program.descriptor.logicalId)
          throw new Error("runtime and program resource logical identities conflict");
        if (moduleUrl.href !== import.meta.url)
          throw new Error("runtimeModule role does not identify the executing resource module");
      });
      const runtimeFiles = await fetchRuntimePayloads(engine, runtimeUrl, acquisitionSignal, perform);
      return perform("program-validation", async () => {
        const wasmPath = rolePath(engine.descriptor, "wasm");
        const wasmInfo = engine.descriptor.files.find((info) => info.path === wasmPath);
        if (wasmInfo.mediaType !== "application/wasm")
          throw new Error("wasm role requires application/wasm");

        const setUrl = new URL(rolePath(program.descriptor, "programSet"), programUrl);
        const programFiles = new Map(Array.from(program.files, ([path, bytes]) =>
          [new URL(path, programUrl).href, bytes]));
        // Use the existing package-set loader with an in-memory byte reader.
        const verifiedBytes = async (url) => {
          const bytes = programFiles.get(String(url));
          if (!bytes) throw new Error(`program member is outside verified inventory: ${url}`);
          return bytes;
        };
        const factory = createVirRuntimeFactory({
          ...hostOptions,
          wasmBytes: runtimeFiles.get(wasmPath),
          fetchBytes: verifiedBytes,
        });
        // Preflight duplicate keys and JSON depth before the existing descriptor parser.
        parseJson(await verifiedBytes(setUrl), "program package-set", manifestLimit);
        const packageSet = await factory.fetchIrPackageSet(setUrl);
        return {
          compatibility,
          // fetchIrPackageSet already owns these verified private bytes.
          packages: packageSet.members.map((member) => member.bytes),
          packageInfo: runtimePackageSetInfo(packageSet),
          instantiate: () => factory.instantiate(),
        };
      });
    },
  });
}
