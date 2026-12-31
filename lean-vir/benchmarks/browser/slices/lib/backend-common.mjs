import { createHash } from "node:crypto";
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { readFile } from "node:fs/promises";
import { join, relative, resolve } from "node:path";

import { median, round } from "./stats.mjs";

export function isRegularFile(filePath) {
  if (typeof filePath !== "string" || filePath.trim() === "" || !existsSync(filePath)) {
    return false;
  }
  try {
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
}

export function isDirectory(dirPath) {
  if (typeof dirPath !== "string" || dirPath.trim() === "" || !existsSync(dirPath)) {
    return false;
  }
  try {
    return statSync(dirPath).isDirectory();
  } catch {
    return false;
  }
}

function readJsonObjectSync(filePath) {
  if (!isRegularFile(filePath)) return { ok: false, value: null };
  try {
    const parsed = JSON.parse(readFileSync(filePath, "utf8"));
    if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) {
      return { ok: false, value: null };
    }
    return { ok: true, value: parsed };
  } catch {
    return { ok: false, value: null };
  }
}

function buildPackageInspection(pkgDir, roleChecks, extra = {}) {
  const dirExists = isDirectory(pkgDir);
  const roles = {
    packageDir: { path: pkgDir, exists: dirExists },
  };
  const missing = [];
  if (!dirExists) {
    missing.push("packageDir");
  }
  for (const [role, entry] of Object.entries(roleChecks)) {
    roles[role] = { path: entry.path, exists: entry.exists };
    if (dirExists && !entry.exists) {
      missing.push(role);
    }
  }
  return {
    valid: missing.length === 0,
    pkgDir,
    roles,
    missing,
    ...extra,
  };
}

export function inspectFirLeanZipPackage(rawPkgDir) {
  const pkgDir = resolve(rawPkgDir);
  const wasmPath = join(pkgDir, "lean-zip-raw.wasm");
  const descPath = join(pkgDir, "lean-zip-raw.wasm.json");
  const rawAdapterPath = join(pkgDir, "lean-zip-raw-browser-adapter.mjs");
  const byteArrayAdapterPath = join(pkgDir, "lean-zip-byte-array-browser-adapter.mjs");
  const sidecarPath = join(pkgDir, "lean-zip-raw.wasm.functions.json");
  const useRawAdapter = isRegularFile(rawAdapterPath);
  const adapterPath = useRawAdapter ? rawAdapterPath : byteArrayAdapterPath;
  const hasSidecar = isRegularFile(sidecarPath);
  return buildPackageInspection(
    pkgDir,
    {
      wasm: { path: wasmPath, exists: isRegularFile(wasmPath) },
      descriptor: { path: descPath, exists: isRegularFile(descPath) },
      adapterJs: { path: adapterPath, exists: isRegularFile(adapterPath) },
    },
    {
      wasmPath,
      descPath,
      rawAdapterPath,
      byteArrayAdapterPath,
      useRawAdapter,
      adapterPath,
      sidecarPath,
      hasSidecar,
    },
  );
}

function resolveManifestRelativePath(pkgDir, rawValue, defaultFilename) {
  if (rawValue === undefined || rawValue === null) {
    return { ok: true, path: join(pkgDir, defaultFilename) };
  }
  if (typeof rawValue !== "string" || rawValue.trim() === "") {
    return { ok: false, path: null };
  }
  return { ok: true, path: join(pkgDir, rawValue) };
}

export function inspectEmscriptenLeanZipPackage(rawPkgDir) {
  const pkgDir = resolve(rawPkgDir);
  const manifestPath = join(pkgDir, "lean-zip-emscripten.manifest.json");
  const manifestRead = readJsonObjectSync(manifestPath);
  const manifest = manifestRead.value;
  const wasmRel = resolveManifestRelativePath(
    pkgDir,
    manifest?.artifacts?.wasm?.file,
    "lean-zip-emscripten.wasm",
  );
  const jsRel = resolveManifestRelativePath(
    pkgDir,
    manifest?.artifacts?.module?.file,
    "lean-zip-emscripten.mjs",
  );
  return buildPackageInspection(
    pkgDir,
    {
      manifest: { path: manifestPath, exists: manifestRead.ok && wasmRel.ok && jsRel.ok },
      wasm: { path: wasmRel.path, exists: wasmRel.ok && isRegularFile(wasmRel.path) },
      moduleJs: { path: jsRel.path, exists: jsRel.ok && isRegularFile(jsRel.path) },
    },
    { manifestPath, manifest, wasmPath: wasmRel.path, moduleJsPath: jsRel.path },
  );
}

export function inspectFirPrettyMPackage(rawPkgDir) {
  const pkgDir = resolve(rawPkgDir);
  const wasmPath = join(pkgDir, "prettyM.wasm");
  const manifestPath = join(pkgDir, "prettyM.wasm.json");
  const buildPath = join(pkgDir, "BUILD.json");
  const adapterPath = join(pkgDir, "prettyM-browser-adapter.mjs");
  const sidecarPath = join(pkgDir, "prettyM.wasm.functions.json");
  const hasSidecar = isRegularFile(sidecarPath);
  return buildPackageInspection(
    pkgDir,
    {
      wasm: { path: wasmPath, exists: isRegularFile(wasmPath) },
      manifest: { path: manifestPath, exists: isRegularFile(manifestPath) },
      build: { path: buildPath, exists: isRegularFile(buildPath) },
      adapterJs: { path: adapterPath, exists: isRegularFile(adapterPath) },
    },
    { wasmPath, manifestPath, buildPath, adapterPath, sidecarPath, hasSidecar },
  );
}

export function inspectEmscriptenPrettyMPackage(rawPkgDir) {
  const pkgDir = resolve(rawPkgDir);
  const manifestPath = join(pkgDir, "prettyM.manifest.json");
  const adapterPath = join(pkgDir, "prettyM-emscripten-adapter.mjs");
  const manifestRead = readJsonObjectSync(manifestPath);
  const manifest = manifestRead.value;
  const wasmRel = resolveManifestRelativePath(pkgDir, manifest?.artifacts?.wasm?.file, "prettyM.wasm");
  const jsRel = resolveManifestRelativePath(pkgDir, manifest?.artifacts?.module?.file, "prettyM.mjs");
  return buildPackageInspection(
    pkgDir,
    {
      manifest: { path: manifestPath, exists: manifestRead.ok && wasmRel.ok && jsRel.ok },
      adapterJs: { path: adapterPath, exists: isRegularFile(adapterPath) },
      wasm: { path: wasmRel.path, exists: wasmRel.ok && isRegularFile(wasmRel.path) },
      moduleJs: { path: jsRel.path, exists: jsRel.ok && isRegularFile(jsRel.path) },
    },
    { manifestPath, manifest, adapterPath, wasmPath: wasmRel.path, moduleJsPath: jsRel.path },
  );
}

export function inspectFirIlluminatePackage(rawPkgDir) {
  const pkgDir = resolve(rawPkgDir);
  const manifestCandidates = [
    join(pkgDir, "illuminate.wasm.manifest.json"),
    join(pkgDir, "illuminate.wasm.json"),
    join(pkgDir, "manifest.json"),
  ];
  const manifestPath = manifestCandidates.find((p) => isRegularFile(p)) ?? null;
  const manifestRead = manifestPath ? readJsonObjectSync(manifestPath) : { ok: true, value: {} };
  const manifest = manifestRead.value ?? {};
  const rawWasmFile = manifest.wasmFile !== undefined ? manifest.wasmFile : manifest.wasm;
  const wasmRel = resolveManifestRelativePath(pkgDir, rawWasmFile, "illuminate.wasm");
  const wasmPath = wasmRel.path;
  const rtOpsPath = wasmPath ? `${wasmPath}.rt-ops.json` : null;
  const sidecarPath = wasmPath ? `${wasmPath}.functions.json` : null;
  const checks = {
    ...(manifestPath ? { manifest: { path: manifestPath, exists: manifestRead.ok && wasmRel.ok } } : {}),
    wasm: { path: wasmPath, exists: wasmRel.ok && isRegularFile(wasmPath) },
  };
  return buildPackageInspection(pkgDir, checks, {
    manifestPath,
    manifest,
    wasmPath,
    rtOpsPath,
    hasRtOps: isRegularFile(rtOpsPath),
    sidecarPath,
    hasSidecar: isRegularFile(sidecarPath),
  });
}

export function inspectEmscriptenIlluminatePackage(rawPkgDir) {
  const pkgDir = resolve(rawPkgDir);
  const manifestPath = join(pkgDir, "illuminate.manifest.json");
  const adapterPath = join(pkgDir, "illuminate-emscripten-adapter.mjs");
  const manifestRead = readJsonObjectSync(manifestPath);
  const manifest = manifestRead.value;
  const wasmRel = resolveManifestRelativePath(pkgDir, manifest?.artifacts?.wasm?.file, "illuminate.wasm");
  const jsRel = resolveManifestRelativePath(pkgDir, manifest?.artifacts?.module?.file, "illuminate.mjs");
  return buildPackageInspection(
    pkgDir,
    {
      manifest: { path: manifestPath, exists: manifestRead.ok && wasmRel.ok && jsRel.ok },
      adapterJs: { path: adapterPath, exists: isRegularFile(adapterPath) },
      wasm: { path: wasmRel.path, exists: wasmRel.ok && isRegularFile(wasmRel.path) },
      moduleJs: { path: jsRel.path, exists: jsRel.ok && isRegularFile(jsRel.path) },
    },
    { manifestPath, manifest, adapterPath, wasmPath: wasmRel.path, moduleJsPath: jsRel.path },
  );
}

export function inspectFirConLechePackage(rawPkgDir) {
  const pkgDir = resolve(rawPkgDir);
  const manifestCandidates = [
    join(pkgDir, "con-leche.wasm.manifest.json"),
    join(pkgDir, "con-leche.wasm.json"),
    join(pkgDir, "manifest.json"),
  ];
  const manifestPath = manifestCandidates.find((p) => isRegularFile(p)) ?? null;
  const manifestRead = manifestPath ? readJsonObjectSync(manifestPath) : { ok: true, value: {} };
  const manifest = manifestRead.value ?? {};
  const rawWasmFile = manifest.wasmFile !== undefined ? manifest.wasmFile : manifest.wasm;
  const wasmRel = resolveManifestRelativePath(pkgDir, rawWasmFile, "con-leche.wasm");
  const wasmPath = wasmRel.path;
  const rtOpsPath = wasmPath ? `${wasmPath}.rt-ops.json` : null;
  const sidecarPath = wasmPath ? `${wasmPath}.functions.json` : null;
  const checks = {
    ...(manifestPath ? { manifest: { path: manifestPath, exists: manifestRead.ok && wasmRel.ok } } : {}),
    wasm: { path: wasmPath, exists: wasmRel.ok && isRegularFile(wasmPath) },
  };
  return buildPackageInspection(pkgDir, checks, {
    manifestPath,
    manifest,
    wasmPath,
    rtOpsPath,
    hasRtOps: isRegularFile(rtOpsPath),
    sidecarPath,
    hasSidecar: isRegularFile(sidecarPath),
  });
}

export function inspectEmscriptenConLechePackage(rawPkgDir) {
  const pkgDir = resolve(rawPkgDir);
  const manifestPath = join(pkgDir, "con-leche.manifest.json");
  const adapterPath = join(pkgDir, "con-leche-emscripten-adapter.mjs");
  const manifestRead = readJsonObjectSync(manifestPath);
  const manifest = manifestRead.value;
  const wasmRel = resolveManifestRelativePath(pkgDir, manifest?.artifacts?.wasm?.file, "con-leche.wasm");
  const jsRel = resolveManifestRelativePath(pkgDir, manifest?.artifacts?.module?.file, "con-leche.mjs");
  return buildPackageInspection(
    pkgDir,
    {
      manifest: { path: manifestPath, exists: manifestRead.ok && wasmRel.ok && jsRel.ok },
      adapterJs: { path: adapterPath, exists: isRegularFile(adapterPath) },
      wasm: { path: wasmRel.path, exists: wasmRel.ok && isRegularFile(wasmRel.path) },
      moduleJs: { path: jsRel.path, exists: jsRel.ok && isRegularFile(jsRel.path) },
    },
    { manifestPath, manifest, adapterPath, wasmPath: wasmRel.path, moduleJsPath: jsRel.path },
  );
}

export function sha256(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

export function sha256Json(obj) {
  return sha256(Buffer.from(JSON.stringify(obj), "utf8"));
}

export function bytesEqual(a, b) {
  if (a.byteLength !== b.byteLength) return false;
  return Buffer.compare(a, b) === 0;
}

/**
 * Relative nanosecond-precision millisecond clock for adapters that accept an
 * injectable `now()` callback (avoids IEEE-754 float64 precision loss on raw
 * monotonic uptime `hrtime.bigint()` values).
 */
export function createHrtimeMsClock() {
  const origin = process.hrtime.bigint();
  return () => Number(process.hrtime.bigint() - origin) / 1e6;
}

export function requireNonEmptyPath(value, message) {
  if (typeof value !== "string" || value.trim() === "") {
    throw new Error(message);
  }
  return resolve(value);
}

export function collectJsFiles(dirPath) {
  const out = [];
  if (!existsSync(dirPath)) return out;
  const walk = (cur) => {
    for (const entry of readdirSync(cur, { withFileTypes: true })) {
      const full = join(cur, entry.name);
      if (entry.isDirectory()) walk(full);
      else if (entry.isFile() && /\.(?:m?js)$/.test(entry.name)) out.push(full);
    }
  };
  walk(dirPath);
  out.sort((a, b) => relative(dirPath, a).localeCompare(relative(dirPath, b)));
  return out;
}

export async function hashTrackedFiles(tracked) {
  const result = {};
  for (const [role, filePath] of Object.entries(tracked)) {
    if (!filePath) continue;
    const bytes = await readFile(filePath);
    result[role] = {
      path: filePath,
      bytes: bytes.byteLength,
      sha256: sha256(bytes),
    };
  }
  return result;
}

/**
 * Register every `.js`/`.mjs` file under `rootDir` in `tracked` and return a
 * helper to compute their deterministic tree SHA-256 once hashed.
 */
export function registerJsTree(tracked, rootDir, keyPrefix) {
  const files = collectJsFiles(rootDir);
  for (const jsFile of files) {
    const rel = relative(rootDir, jsFile).split("\\").join("/");
    tracked[`${keyPrefix}:${rel}`] = jsFile;
  }
  return {
    files,
    computeTreeSha256(hashes) {
      return sha256Json(
        files.map((jsFile) => {
          const rel = relative(rootDir, jsFile).split("\\").join("/");
          return [rel, hashes[`${keyPrefix}:${rel}`].sha256];
        }),
      );
    },
  };
}

export function makeIdentityVerifier(trackedFiles, initialHashes) {
  return async function verifyIdentity() {
    const changes = [];
    for (const [role, filePath] of Object.entries(trackedFiles)) {
      if (!filePath) continue;
      if (!existsSync(filePath)) {
        changes.push({ role, path: filePath, reason: "missing_after_run" });
        continue;
      }
      const bytes = await readFile(filePath);
      const actualSha = sha256(bytes);
      const expectedSha = initialHashes[role]?.sha256;
      if (actualSha !== expectedSha) {
        changes.push({
          role,
          path: filePath,
          reason: "sha256_changed",
          before: expectedSha,
          after: actualSha,
        });
      }
    }
    return {
      checkedAt: new Date().toISOString(),
      checkedRoles: Object.keys(trackedFiles).filter((k) => Boolean(trackedFiles[k])),
      drifted: changes.length > 0,
      changes,
    };
  };
}

/**
 * Fail closed if a FIR `*.wasm.functions.json` sidecar does not match the
 * loaded Wasm artifact's SHA-256 and byte length.
 */
export async function verifyFirSidecar(sidecarPath, wasmPath, wasmHash, label) {
  const sidecarDoc = JSON.parse(await readFile(sidecarPath, "utf8"));
  const sidecarWasmSha = sidecarDoc.artifact?.sha256 ?? sidecarDoc.wasmSha256 ?? null;
  const sidecarWasmBytes = sidecarDoc.artifact?.byteLength ?? sidecarDoc.wasmBytes ?? null;
  if (sidecarWasmSha && sidecarWasmSha !== wasmHash.sha256) {
    throw new Error(
      `${label}: stale sidecar ${sidecarPath} targets sha256:${sidecarWasmSha}, but ${wasmPath} is sha256:${wasmHash.sha256}`,
    );
  }
  if (sidecarWasmBytes !== null && sidecarWasmBytes !== wasmHash.bytes) {
    throw new Error(
      `${label}: stale sidecar ${sidecarPath} targets ${sidecarWasmBytes} bytes, but ${wasmPath} is ${wasmHash.bytes} bytes`,
    );
  }
}

export function verifyManifestArtifact(label, filePath, bytes, declared, prefix = "Emscripten") {
  if (!declared || typeof declared !== "object") return;
  const expectedBytes = declared.byteLength ?? declared.bytes ?? null;
  if (expectedBytes !== null && bytes.byteLength !== expectedBytes) {
    throw new Error(
      `${prefix} manifest mismatch for ${label} (${filePath}): declared ${expectedBytes} bytes, found ${bytes.byteLength} bytes`,
    );
  }
  if (declared.sha256) {
    const actualSha = sha256(bytes);
    if (actualSha !== declared.sha256) {
      throw new Error(
        `${prefix} manifest mismatch for ${label} (${filePath}): declared sha256:${declared.sha256}, found sha256:${actualSha}`,
      );
    }
  }
}

const DEFAULT_KNOWN_BACKENDS = Object.freeze([
  "native",
  "vir",
  "vir-fallback",
  "vir-client-native",
  "fir-native",
  "emscripten",
]);

/**
 * Split a comma-separated `--backends` argument while keeping paired VIR
 * overrides (`vir:/a.wasm,/a.irpkg`, `vir-fallback:...`, `vir-client-native:...`)
 * intact instead of splitting on the inner pair comma.
 */
export function splitBackendSpecList(raw, knownBackends = DEFAULT_KNOWN_BACKENDS) {
  const rawParts = raw
    .split(",")
    .map((s) => s.trim())
    .filter(Boolean);
  const specs = [];
  const startsWithKnownBackend = (token) =>
    knownBackends.some((k) => token === k || token.startsWith(`${k}:`));
  for (let i = 0; i < rawParts.length; i += 1) {
    const cur = rawParts[i];
    const isVirOverride =
      cur.startsWith("vir:") ||
      cur.startsWith("vir-fallback:") ||
      cur.startsWith("vir-client-native:");
    if (
      isVirOverride &&
      !cur.includes(",") &&
      i + 1 < rawParts.length &&
      !startsWithKnownBackend(rawParts[i + 1])
    ) {
      specs.push(`${cur},${rawParts[i + 1]}`);
      i += 1;
    } else {
      specs.push(cur);
    }
  }
  return specs;
}

/**
 * Parse a backend spec of the form `<kind>`, `<kind>:<overridePath>`, or
 * `<virKind>:<wasmPath>,<irpkgPath>`.
 */
export function parseBackendSpecFor(
  spec,
  knownBackends,
  { pairedVirKinds = [], unknownPrefix = "unknown backend" } = {},
) {
  const idx = spec.indexOf(":");
  if (idx === -1) {
    if (!knownBackends.includes(spec)) {
      throw new Error(
        `${unknownPrefix} "${spec}"; expected one of ${knownBackends.join(", ")}`,
      );
    }
    return { kind: spec, overridePath: null, overrideIrpkgPath: null, label: spec };
  }
  const kind = spec.slice(0, idx);
  const rawOverride = spec.slice(idx + 1);
  if (!knownBackends.includes(kind)) {
    throw new Error(
      `${unknownPrefix} "${kind}" in "${spec}"; expected one of ${knownBackends.join(", ")}`,
    );
  }
  if (!rawOverride) {
    throw new Error(`empty override path in backend spec "${spec}"`);
  }
  if (pairedVirKinds.includes(kind) && rawOverride.includes(",")) {
    const parts = rawOverride.split(",");
    if (parts.length !== 2 || !parts[0] || !parts[1]) {
      throw new Error(
        `invalid paired VIR override "${spec}"; expected ${kind}:<wasmPath>,<irpkgPath>`,
      );
    }
    return {
      kind,
      overridePath: resolve(parts[0]),
      overrideIrpkgPath: resolve(parts[1]),
      label: spec,
    };
  }
  return {
    kind,
    overridePath: resolve(rawOverride),
    overrideIrpkgPath: null,
    label: spec,
  };
}

/**
 * Compute per-phase medians (ms) across measured repeats.
 */
export function summarizePhaseTimings(phaseSamples) {
  if (!Array.isArray(phaseSamples) || phaseSamples.length === 0) return null;
  const pick = (key) => {
    const vals = phaseSamples.map((p) => p[key]).filter((v) => Number.isFinite(v));
    return vals.length > 0 ? round(median(vals), 4) : null;
  };
  return {
    marshalMs: pick("marshalMs"),
    executeMs: pick("executeMs"),
    decodeMs: pick("decodeMs"),
    totalMs: pick("totalMs"),
  };
}
