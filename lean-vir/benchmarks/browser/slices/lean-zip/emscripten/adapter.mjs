import { readFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { pathToFileURL } from "node:url";

import {
  inspectEmscriptenLeanZipPackage,
  verifyManifestArtifact,
} from "../../lib/backend-common.mjs";

const REQUIRED_EXPORTS = Object.freeze([
  "fir_lean_zip_c_input_alloc",
  "fir_lean_zip_c_compress",
  "fir_lean_zip_c_result_ptr",
  "fir_lean_zip_c_result_len",
  "fir_lean_zip_c_release",
]);

/**
 * Load a lean-zip Emscripten package directory in Node from
 * `lean-zip-emscripten.manifest.json`, `lean-zip-emscripten.mjs`, and
 * `lean-zip-emscripten.wasm`, running its Lean module initializer.
 */
export async function loadEmscriptenLeanZipPackage(packageDir) {
  const dir = resolve(packageDir);
  const pkg = inspectEmscriptenLeanZipPackage(dir);
  if (!pkg.valid) {
    throw new Error(
      `Emscripten lean-zip package at "${dir}" is missing required file(s): ${pkg.missing.join(", ")}`,
    );
  }
  const { manifest, wasmPath, moduleJsPath: jsPath } = pkg;

  const t0 = performance.now();
  const [wasmBytes, jsBytes] = await Promise.all([
    readFile(wasmPath),
    readFile(jsPath),
  ]);
  verifyManifestArtifact("wasm", wasmPath, wasmBytes, manifest.artifacts?.wasm);
  verifyManifestArtifact("module", jsPath, jsBytes, manifest.artifacts?.module);
  const mod = await import(pathToFileURL(jsPath).href);
  const factory = mod.default;
  if (typeof factory !== "function") {
    throw new Error(`Emscripten module ${jsPath} has no default factory export`);
  }
  const instance = await factory({
    wasmBinary: wasmBytes,
    locateFile: (file) => join(dirname(wasmPath), file),
  });

  const initSymbol = manifest.abi?.initialize ?? "fir_lcnf_c_initialize";
  const initFn = instance[`_${initSymbol}`] ?? instance.asm?.[initSymbol];
  if (typeof initFn !== "function") {
    throw new Error(`Emscripten lean-zip package missing initializer ${initSymbol}`);
  }
  const initCode = initFn();
  if (initCode !== 0) {
    throw new Error(`Emscripten module initializer ${initSymbol} failed with status ${initCode}`);
  }
  const prepareMs = performance.now() - t0;

  const getExport = (name) => instance[`_${name}`] ?? instance.asm?.[name];
  const exports = {};
  for (const name of REQUIRED_EXPORTS) {
    const fn = getExport(name);
    if (typeof fn !== "function") {
      throw new Error(`Emscripten lean-zip package missing export ${name}`);
    }
    exports[name] = fn;
  }
  if (!(instance.HEAPU8 instanceof Uint8Array)) {
    throw new Error("Emscripten lean-zip package does not expose HEAPU8");
  }

  let disposed = false;
  function compressRawTimed(input, level) {
    if (disposed) throw new Error("Emscripten adapter has been disposed");
    const totalStart = process.hrtime.bigint();
    const ptr = exports.fir_lean_zip_c_input_alloc(input.byteLength);
    if (ptr === 0) throw new Error("fir_lean_zip_c_input_alloc failed");
    try {
      if (input.byteLength !== 0) {
        instance.HEAPU8.set(input, ptr);
      }
      const execStart = process.hrtime.bigint();
      const status = exports.fir_lean_zip_c_compress(input.byteLength, level);
      const decodeStart = process.hrtime.bigint();
      const marshalNs = Number(execStart - totalStart);
      const executeNs = Number(decodeStart - execStart);
      if (status !== 0) {
        throw new Error(`fir_lean_zip_c_compress failed with status ${status}`);
      }
      const outPtr = exports.fir_lean_zip_c_result_ptr();
      const outLen = exports.fir_lean_zip_c_result_len();
      const bytes = instance.HEAPU8.slice(outPtr, outPtr + outLen);
      exports.fir_lean_zip_c_release();
      const end = process.hrtime.bigint();
      const decodeNs = Number(end - decodeStart);
      const totalNs = Number(end - totalStart);
      return {
        bytes,
        timings: {
          marshalMs: marshalNs / 1e6,
          executeMs: executeNs / 1e6,
          decodeMs: decodeNs / 1e6,
          totalMs: totalNs / 1e6,
          executeNs,
          totalNs,
        },
      };
    } catch (error) {
      exports.fir_lean_zip_c_release();
      throw error;
    }
  }
  return {
    manifest,
    wasmPath,
    wasmBytes,
    prepareMs,
    compressRawTimed,
    compressRaw(input, level) {
      return compressRawTimed(input, level).bytes;
    },
    dispose() {
      if (!disposed) {
        exports.fir_lean_zip_c_release();
        disposed = true;
      }
    },
  };
}
