/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { createVirRuntimeFactory } from "./vir-runtime.js";
import { runtimePackageSetInfo, validateIrPackageSetDescriptor } from "./runtime/factory-core.js";
import { requireSha256 } from "./runtime/vir-codec.js";
import {
  creationError, openOwnedProgram, readOwnedProgramRoot, runProgramOperation,
} from "./resources/owned-program.js";
import {
  decodeResourcePack, parseJson, RESOURCE_PACK_LIMIT, validateEnvelope, verifyResourceFile, watchPackDescriptor,
} from "./resources/descriptor.js";
import { snapshotExpectedExports } from "./resources/program-exports.js";
import { assertResourceCompatibility } from "./resources/compatibility.js";

export { LeanArgumentError, LeanError, ProgramCreationError } from "./runtime/errors.js";

const manifestLimit = 4 * 1024 * 1024 + 1024;
const acquisitionTimeoutMs = 120000;
const preparedAssets = new WeakMap();
const consumedPorts = new WeakSet();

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

async function fetchBounded(url, limit, signal, mediaType = null, progress, observe) {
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
  const identityLength = (encoding == null || encoding === "identity") ? length : null;
  if (identityLength !== null && (!/^\d+$/.test(identityLength) || Number(identityLength) > limit)) {
    await response.body?.cancel();
    throw new Error(`resource ${url}: length exceeds ${limit}`);
  }
  const total = identityLength === null ? null : Number(identityLength);
  progress?.(0, total);
  if (response.body == null) {
    const bytes = new Uint8Array(await response.arrayBuffer());
    if (bytes.length > limit)
      throw new Error(`resource ${url}: length exceeds ${limit}`);
    progress?.(bytes.length, total !== null && total >= bytes.length ? total : null);
    return bytes;
  }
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
      progress?.(size, total !== null && total >= size ? total : null);
      if (size !== total) observe?.(chunks, size);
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

async function fetchRuntimeManifest(url, { signal, perform }, report) {
  const value = await perform("runtime-manifest", async () =>
    parseJson(
      await fetchBounded(url, manifestLimit, signal, "application/json",
        report && ((loaded, total) => report("runtime-manifest", loaded, total))),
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

async function fetchProgramPack(url, { signal, perform }, report, ready) {
  const bytes = await perform("program-pack", () =>
    fetchBounded(url, RESOURCE_PACK_LIMIT, signal, null,
      report && ((loaded, total) => report("program-pack", loaded, total)),
      watchPackDescriptor(ready)),
  );
  const pack = await perform("integrity", () => decodeResourcePack(bytes, signal), { bundle: "program" });
  await perform("program-pack", () => {
    if (pack.descriptor.kind !== "program")
      throw new Error("incorrect resource bundle kind");
  });
  return pack;
}

async function fetchRuntimePayloads({ descriptor }, url, { signal, perform }, report) {
  const wasmPath = rolePath(descriptor, "wasm");
  const paths = new Set([rolePath(descriptor, "runtimeModule"), wasmPath]);
  // Notices stay in the published inventory. Only these two roles are needed
  // to execute the runtime.
  const files = descriptor.files.filter((info) => paths.has(info.path));
  const total = files.reduce((size, info) => size + info.byteLength, 0);
  let downloaded = 0;
  report?.("runtime-payloads", 0, total);
  const entries = await Promise.all(files.map(async (info) => {
    const fileUrl = new URL(info.path, url);
    const mime = info.mediaType === "application/wasm" || info.mediaType === "text/javascript"
      ? info.mediaType : null;
    const context = { bundle: "runtime", path: info.path.slice(0, 256) };
    let previous = 0;
    const bytes = await perform("resource-fetch", () =>
      fetchBounded(fileUrl, info.byteLength, signal, mime, report && ((loaded) => {
        if (loaded === previous) return;
        downloaded += loaded - previous;
        previous = loaded;
        report("runtime-payloads", downloaded, total);
      })), context);
    await perform("integrity", () => verifyResourceFile(bytes, info), context);
    return [info.path, bytes];
  }));
  return new Map(entries).get(wasmPath);
}

function programMembers(pack, programUrl) {
  const setPath = rolePath(pack.descriptor, "programSet");
  const setUrl = new URL(setPath, programUrl);
  const prefix = setPath.slice(0, setPath.lastIndexOf("/") + 1);
  const descriptor = validateIrPackageSetDescriptor(
    parseJson(pack.files.get(setPath), "program package-set", manifestLimit),
  );
  const inventory = new Map(pack.descriptor.files.map((info) => [info.path, info]));
  const members = descriptor.packages.map((member) => {
    const path = prefix + member.path;
    const info = inventory.get(path);
    const bytes = pack.files.get(path);
    if (!info || !bytes)
      throw new Error("program member is outside verified inventory: " + path);
    if (member.byteLength !== info.byteLength || member.sha256 !== info.sha256)
      throw new Error("program member does not match verified inventory: " + path);
    return { ...member, url: new URL(member.path, setUrl), bytes };
  });
  return {
    packages: members.map((member) => member.bytes),
    packageInfo: runtimePackageSetInfo({ ...descriptor, descriptorUrl: setUrl, members }),
  };
}

async function acquireRuntime(engine, program, runtimeUrl, operation, report) {
  const compatibility = engine.descriptor.compatibility;
  const moduleUrl = new URL(rolePath(engine.descriptor, "runtimeModule"), runtimeUrl);
  await operation.perform("compatibility", () => {
    if (compatibility.virVersion !== program.compatibility.virVersion ||
        compatibility.leanRevision !== program.compatibility.leanRevision)
      throw new Error("incompatible runtime and program resource bundles");
    assertResourceCompatibility(compatibility);
    if (engine.descriptor.logicalId === program.logicalId)
      throw new Error("runtime and program resource logical identities conflict");
    if (moduleUrl.href !== import.meta.url)
      throw new Error("runtimeModule role does not identify the executing resource module");
  });
  return fetchRuntimePayloads(engine, runtimeUrl, operation, report);
}

async function acquireProgram(runtimeUrl, programUrl, operation, report) {
  const { perform, checkStopped } = operation;
  await perform("runtime-creation", requireSha256);
  const runtime = fetchRuntimeManifest(runtimeUrl, operation, report);
  let ready;
  const preview = new Promise(resolve => { ready = resolve; });
  const pack = fetchProgramPack(programUrl, operation, report, ready);
  // Only downloads can overlap. Non-streaming and single-chunk packs take
  // the fully checked path. Never compile or install from a partial pack.
  const descriptor = Promise.race([preview, pack.then(value => value.descriptor)]);
  const payloads = Promise.all([runtime, descriptor]).then(([engine, program]) =>
    acquireRuntime(engine, program, runtimeUrl, operation, report));
  const [engine, program, wasmBytes] = await Promise.all([runtime, pack, payloads]);
  const compatibility = engine.descriptor.compatibility;
  return perform("program-validation", () => {
    report?.("program-validation");
    checkStopped();
    const wasmPath = rolePath(engine.descriptor, "wasm");
    const wasmInfo = engine.descriptor.files.find((info) => info.path === wasmPath);
    if (wasmInfo.mediaType !== "application/wasm")
      throw new Error("wasm role requires application/wasm");

    const { packages, packageInfo } = programMembers(program, programUrl);
    const root = readOwnedProgramRoot(compatibility, packages, packageInfo);
    return { compatibility, packages, packageInfo, root, wasmBytes };
  });
}

function progressReporter(onProgress, signal) {
  if (onProgress === undefined) return undefined;
  return (phase, loaded = null, total = null) => {
    if (signal.aborted) return;
    try {
      // The callback observes the load. Its return value never delays admission.
      const result = onProgress(Object.freeze({ phase, loaded, total }));
      if (result !== undefined) Promise.resolve(result).catch(() => {});
    } catch {
      // A broken progress display does not fail a valid program.
    }
  };
}

function checkCommonOptions({ signal, onProgress }) {
  if (signal !== undefined && !(signal instanceof AbortSignal))
    throw new TypeError("signal must be an AbortSignal");
  if (onProgress !== undefined && typeof onProgress !== "function")
    throw new TypeError("onProgress must be a function");
}

function programUrls(options, operation) {
  function read(key, phase) {
    try {
      return requireResourceUrl(options[key]);
    } catch (cause) {
      throw creationError(phase, cause, {}, undefined, operation);
    }
  }
  return [read("runtimeManifestUrl", "runtime-manifest"), read("programPackUrl", "program-pack")];
}

const urlOptions = ["runtimeManifestUrl", "programPackUrl"];
const progressOptions = ["signal", "onProgress"];
const hostKeys = ["hostBindings", "defaultHostBindings", "requireHostBindings", "imports"];

function requireOptions(options, allowed, message) {
  if (!options || typeof options !== "object" || Array.isArray(options) ||
      Reflect.ownKeys(options).some((key) => !allowed.includes(key)))
    throw new TypeError(message);
}

async function compileRuntime(wasmBytes, report, { checkStopped }) {
  report?.("compile");
  checkStopped();
  const module = await WebAssembly.compile(wasmBytes);
  checkStopped();
  return module;
}

function assetHandle(assets) {
  let compacted = false;
  const handle = Object.freeze({
    share() {
      if (!compacted) {
        // Structured clone copies each backing buffer, including bytes outside a view.
        assets.packages = assets.packages.map((bytes) => bytes.slice());
        compacted = true;
      }
      const { port1, port2 } = new MessageChannel();
      try {
        port1.postMessage({ ...assets, moduleUrl: import.meta.url });
        return port2;
      } catch (error) {
        port2.close();
        throw error;
      } finally {
        port1.close();
      }
    },
  });
  preparedAssets.set(handle, assets);
  return handle;
}

// A port is an explicit trusted worker handoff. The sender's private snapshot
// crosses via structured clone, with no application-visible arrays to mutate.
async function receiveAssets(port, signal) {
  let onAbort;
  try {
    const assets = await new Promise((resolve, reject) => {
      onAbort = () => reject(signal.reason);
      signal.addEventListener("abort", onAbort, { once: true });
      port.onmessage = ({ data }) => resolve(data);
      port.onmessageerror = () => reject(new Error("cannot deserialize prepared program assets"));
    });
    if (assets?.moduleUrl !== import.meta.url || !(assets.module instanceof WebAssembly.Module) ||
        !Array.isArray(assets.packages) || assets.packages.length === 0 || !Array.isArray(assets.root?.manifest?.exports) ||
        assets.packageInfo?.members?.length !== assets.packages.length ||
        assets.packages.some((bytes) => !(bytes instanceof Uint8Array)))
      throw new TypeError("prepared assets must come from the matching VIR runtime module");
    assertResourceCompatibility(assets.compatibility);
    return assets;
  } finally {
    signal.removeEventListener("abort", onAbort);
    port.onmessage = null;
    port.onmessageerror = null;
  }
}

/** Fetch, verify and compile one matching runtime and program set for reuse. */
export async function prepareProgramAssets(options) {
  const message = "prepareProgramAssets expects runtimeManifestUrl, programPackUrl and optional signal or onProgress";
  requireOptions(options, [...urlOptions, ...progressOptions], message);
  if (!urlOptions.every((key) => Object.hasOwn(options, key))) throw new TypeError(message);
  const { signal, onProgress } = options;
  checkCommonOptions({ signal, onProgress });
  const operation = "program asset preparation";
  const urls = programUrls(options, operation);
  return runProgramOperation({ signal, initialPhase: "runtime-manifest", acquisitionTimeoutMs, operation },
    async (state) => {
      const report = progressReporter(onProgress, state.signal);
      const { wasmBytes, ...assets } = await acquireProgram(...urls, state, report);
      const module = await state.perform("runtime-creation", () => compileRuntime(wasmBytes, report, state));
      return assetHandle({ ...assets, module });
    });
}

/** Open one independent Lean instance from URLs or previously prepared assets. */
export async function createProgram(options) {
  const message = "createProgram expects runtimeManifestUrl and programPackUrl, or prepared assets, with optional expectedExports, signal, onProgress or host configuration";
  requireOptions(options, [...urlOptions, ...progressOptions, ...hostKeys, "prepared", "expectedExports"], message);
  const usePrepared = Object.hasOwn(options, "prepared");
  if (usePrepared ? urlOptions.some((key) => Object.hasOwn(options, key))
                  : !urlOptions.every((key) => Object.hasOwn(options, key)))
    throw new TypeError(message);
  const prepared = usePrepared ? options.prepared : null;
  const localAssets = preparedAssets.get(prepared);
  const port = usePrepared && !localAssets ? prepared : null;
  if (usePrepared && !localAssets) {
    if (!(typeof MessagePort === "function" && port instanceof MessagePort))
      throw new TypeError("prepared must be a handle or port from prepareProgramAssets");
    if (consumedPorts.has(port))
      throw creationError("program-validation", new TypeError("prepared asset port has already been consumed"));
    // Admission transfers ownership before callbacks, option getters or cancellation.
    consumedPorts.add(port);
  }
  try {
    const { signal, onProgress } = options;
    checkCommonOptions({ signal, onProgress });
    let expected;
    try {
      expected = snapshotExpectedExports(options.expectedExports);
    } catch (cause) {
      throw creationError("program-validation", cause);
    }
    const urls = usePrepared ? null : programUrls(options);
    const hostOptions = {};
    for (const key of hostKeys) {
      if (Object.hasOwn(options, key)) hostOptions[key] = options[key];
    }
    return await openOwnedProgram({
      signal,
      expected,
      initialPhase: usePrepared ? "program-validation" : "runtime-manifest",
      acquisitionTimeoutMs: localAssets ? null : acquisitionTimeoutMs,
      async prepare(state) {
        const report = progressReporter(onProgress, state.signal);
        let assets;
        if (usePrepared) {
          report?.("program-validation");
          state.checkStopped();
          assets = localAssets ?? await state.perform("program-validation", () => receiveAssets(port, state.signal));
        } else {
          assets = await acquireProgram(...urls, state, report);
        }
        return {
          packages: assets.packages,
          packageInfo: assets.packageInfo,
          root: assets.root,
          async instantiate() {
            const wasmModule = assets.module ?? await compileRuntime(assets.wasmBytes, report, state);
            report?.("instantiate");
            state.checkStopped();
            return createVirRuntimeFactory({ ...hostOptions, wasmModule }).instantiate();
          },
        };
      },
    });
  } finally {
    port?.close();
  }
}
