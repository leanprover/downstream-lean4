import { existsSync } from "node:fs";
import { dirname, join, resolve } from "node:path";

import {
  inspectEmscriptenIlluminatePackage,
  inspectEmscriptenLeanZipPackage,
  inspectEmscriptenPrettyMPackage,
  inspectFirIlluminatePackage,
  inspectFirLeanZipPackage,
  inspectFirPrettyMPackage,
  isDirectory,
  isRegularFile,
} from "./backend-common.mjs";

function assertOptionalDirExists(dirPath, flagName) {
  if (dirPath === null || dirPath === undefined) return null;
  const resolved = resolve(dirPath);
  if (!existsSync(resolved)) {
    throw new Error(`${flagName} directory does not exist: "${resolved}"`);
  }
  if (!isDirectory(resolved)) {
    throw new Error(`${flagName} is not a directory: "${resolved}"`);
  }
  return resolved;
}

function resolveCandidate(explicitValue, candidates, predicate) {
  if (explicitValue !== null && explicitValue !== undefined) {
    const p = resolve(explicitValue);
    return {
      path: p,
      exists: predicate(p),
      source: "explicit",
      checked: [p],
    };
  }
  const checked = [];
  for (const c of candidates) {
    if (!c || !c.path) continue;
    const p = resolve(c.path);
    checked.push(p);
    if (predicate(p)) {
      return { path: p, exists: true, source: c.source, checked };
    }
  }
  return { path: null, exists: false, source: "unresolved", checked };
}

/**
 * Inspect an explicit or convention-discovered package directory using the
 * exact mandatory-file inspector shared with the backend loaders.
 *
 * - Explicit packages are inspected directly and NEVER substituted.
 * - Auto-discovered candidates are skipped unless ALL mandatory files exist.
 */
function resolvePackageCandidate(explicitValue, candidates, inspector) {
  if (explicitValue !== null && explicitValue !== undefined) {
    const info = inspector(explicitValue);
    return {
      path: info.pkgDir,
      exists: info.valid,
      source: "explicit",
      roles: Object.fromEntries(
        Object.entries(info.roles).map(([role, entry]) => [
          role,
          { path: entry.path, exists: entry.exists, source: "explicit" },
        ]),
      ),
      missing: info.missing,
    };
  }
  for (const c of candidates) {
    if (!c || !c.path) continue;
    const info = inspector(c.path);
    if (info.valid) {
      return {
        path: info.pkgDir,
        exists: true,
        source: c.source,
        roles: Object.fromEntries(
          Object.entries(info.roles).map(([role, entry]) => [
            role,
            { path: entry.path, exists: entry.exists, source: c.source },
          ]),
        ),
        missing: [],
      };
    }
  }
  return {
    path: null,
    exists: false,
    source: "unresolved",
    roles: {
      packageDir: { path: null, exists: false, source: "unresolved" },
    },
    missing: ["packageDir"],
  };
}

/**
 * Resolve slice artifact paths from explicit flags plus optional convention
 * roots (`--artifacts-dir`, `--fir-root`, `--vir-root`).
 *
 * Explicit flags always take precedence and are never silently overridden.
 * Explicit `--artifacts-dir` and `--fir-root` fail closed if they do not exist.
 */
export function resolveSliceArtifacts(slice, opts) {
  const virRoot = assertOptionalDirExists(opts.virRoot, "--vir-root");
  const artifactsDir = assertOptionalDirExists(opts.artifactsDir ?? null, "--artifacts-dir");
  const firRoot = assertOptionalDirExists(opts.firRoot ?? null, "--fir-root");
  const projectDir = assertOptionalDirExists(opts.projectDir ?? null, "--project-dir");

  const hasExplicitVirWasm = opts.virWasm !== null && opts.virWasm !== undefined;
  const virWasmRes = resolveCandidate(
    opts.virWasm ?? null,
    virRoot ? [{ path: join(virRoot, "web/public/vir-upstream.wasm"), source: "vir-root" }] : [],
    isRegularFile,
  );

  // Restrict automatic dev-wasm discovery strictly to the selected Wasm family:
  // when `--vir-wasm` is explicit, NEVER fall back to `<virRoot>/web/public/vir-upstream.dev.wasm`
  // (only check a sibling `.dev.wasm` of the explicit `--vir-wasm` when it exists and is not already `.dev.wasm`).
  const virDevCandidates = [];
  if (hasExplicitVirWasm) {
    if (virWasmRes.exists && virWasmRes.path && !virWasmRes.path.endsWith(".dev.wasm")) {
      virDevCandidates.push({
        path: virWasmRes.path.replace(/\.wasm$/, ".dev.wasm"),
        source: "explicit-sibling",
      });
    }
  } else if (virRoot) {
    virDevCandidates.push({
      path: join(virRoot, "web/public/vir-upstream.dev.wasm"),
      source: "vir-root",
    });
  }
  const virDevWasmRes = resolveCandidate(opts.virDevWasm ?? null, virDevCandidates, isRegularFile);
  const virRuntimeJsPath = virRoot ? join(virRoot, "web/src/vir-runtime-node.js") : null;
  const virRuntimeJsExists = isRegularFile(virRuntimeJsPath);

  const envSkillDir =
    typeof process.env.LEAN_PROFILE_SKILL_DIR === "string" &&
    process.env.LEAN_PROFILE_SKILL_DIR.trim() !== ""
      ? process.env.LEAN_PROFILE_SKILL_DIR.trim()
      : null;
  const skillDir = opts.profileSkillDir ?? envSkillDir;
  const resolvedSkillDir = skillDir ? resolve(skillDir) : null;
  const buildReviewPy = resolvedSkillDir ? join(resolvedSkillDir, "scripts/build_review.py") : null;
  const summarizeProfilePy = resolvedSkillDir
    ? join(resolvedSkillDir, "scripts/summarize_profile.py")
    : null;
  const leanProfileSkill = {
    dir: resolvedSkillDir,
    buildReviewPy: isRegularFile(buildReviewPy) ? buildReviewPy : null,
    summarizeProfilePy: isRegularFile(summarizeProfilePy) ? summarizeProfilePy : null,
  };

  const nextOpts = { ...opts };
  if (!hasExplicitVirWasm && virWasmRes.exists) nextOpts.virWasm = virWasmRes.path;
  if (!nextOpts.virDevWasm && virDevWasmRes.exists) nextOpts.virDevWasm = virDevWasmRes.path;

  const backends = {};

  if (slice === "lean-zip") {
    const nativeRes = resolveCandidate(
      opts.nativeBin ?? null,
      [
        ...(projectDir
          ? [{ path: join(projectDir, ".lake/build/bin/leanZipSliceBench"), source: "project-dir" }]
          : []),
        ...(artifactsDir
          ? [
              {
                path: join(artifactsDir, "lean-zip/vir-and-native/project/.lake/build/bin/leanZipSliceBench"),
                source: "artifacts-dir",
              },
              {
                path: join(artifactsDir, "lean-zip/vir-fallback/project/.lake/build/bin/leanZipSliceBench"),
                source: "artifacts-dir",
              },
              {
                path: join(artifactsDir, "lean-zip/project/.lake/build/bin/leanZipSliceBench"),
                source: "artifacts-dir",
              },
              {
                path: join(artifactsDir, "project/.lake/build/bin/leanZipSliceBench"),
                source: "artifacts-dir",
              },
            ]
          : []),
      ],
      isRegularFile,
    );
    if (!nextOpts.nativeBin && nativeRes.exists) nextOpts.nativeBin = nativeRes.path;

    const fallbackIrpkgRes = resolveCandidate(
      opts.virFallbackIrpkg ?? null,
      artifactsDir
        ? [
            { path: join(artifactsDir, "lean-zip/vir-fallback/lean-zip-slice.irpkg"), source: "artifacts-dir" },
            { path: join(artifactsDir, "lean-zip/vir-and-native/lean-zip-slice.irpkg"), source: "artifacts-dir" },
            { path: join(artifactsDir, "lean-zip/lean-zip-slice.irpkg"), source: "artifacts-dir" },
            { path: join(artifactsDir, "lean-zip-slice.irpkg"), source: "artifacts-dir" },
          ]
        : [],
      isRegularFile,
    );
    if (!nextOpts.virFallbackIrpkg && fallbackIrpkgRes.exists) {
      nextOpts.virFallbackIrpkg = fallbackIrpkgRes.path;
    }
    const probeRes = resolveCandidate(
      opts.virProbeIrpkg ?? null,
      fallbackIrpkgRes.exists && fallbackIrpkgRes.path
        ? [{ path: join(dirname(fallbackIrpkgRes.path), "native-extern-probe.irpkg"), source: fallbackIrpkgRes.source }]
        : [],
      isRegularFile,
    );
    if (!nextOpts.virProbeIrpkg && probeRes.exists) {
      nextOpts.virProbeIrpkg = probeRes.path;
      nextOpts._discoveredVirProbeIrpkg = true;
    }

    const cnWasmRes = resolveCandidate(
      opts.virClientNativeWasm ?? null,
      artifactsDir
        ? [
            { path: join(artifactsDir, "lean-zip/vir-client-native/vir-client-native.wasm"), source: "artifacts-dir" },
            { path: join(artifactsDir, "vir-client-native.wasm"), source: "artifacts-dir" },
          ]
        : [],
      isRegularFile,
    );
    if (!nextOpts.virClientNativeWasm && cnWasmRes.exists) {
      nextOpts.virClientNativeWasm = cnWasmRes.path;
    }
    const cnIrpkgRes = resolveCandidate(
      opts.virClientNativeIrpkg ?? null,
      artifactsDir
        ? [
            {
              path: join(artifactsDir, "lean-zip/vir-client-native/lean-zip-slice-client-native.irpkg"),
              source: "artifacts-dir",
            },
            {
              path: join(artifactsDir, "lean-zip-slice-client-native.irpkg"),
              source: "artifacts-dir",
            },
          ]
        : [],
      isRegularFile,
    );
    if (!nextOpts.virClientNativeIrpkg && cnIrpkgRes.exists) {
      nextOpts.virClientNativeIrpkg = cnIrpkgRes.path;
    }

    const firRes = resolvePackageCandidate(
      opts.firPackage ?? null,
      [
        ...(artifactsDir
          ? [
              { path: join(artifactsDir, "lean-zip/fir"), source: "artifacts-dir" },
              { path: join(artifactsDir, "lean-zip/fir-package"), source: "artifacts-dir" },
            ]
          : []),
        ...(firRoot
          ? [
              { path: join(firRoot, ".deps/validation/slices-4371/lean-zip/package"), source: "fir-root" },
              { path: join(firRoot, ".deps/examples-build/lean-zip"), source: "fir-root" },
            ]
          : []),
      ],
      inspectFirLeanZipPackage,
    );
    if (!nextOpts.firPackage && firRes.exists) nextOpts.firPackage = firRes.path;

    const emccRes = resolvePackageCandidate(
      opts.emscriptenPackage ?? null,
      artifactsDir
        ? [
            { path: join(artifactsDir, "lean-zip/emscripten"), source: "artifacts-dir" },
            { path: join(artifactsDir, "lean-zip/emscripten-4371"), source: "artifacts-dir" },
            { path: join(artifactsDir, "emscripten"), source: "artifacts-dir" },
          ]
        : [],
      inspectEmscriptenLeanZipPackage,
    );
    if (!nextOpts.emscriptenPackage && emccRes.exists) nextOpts.emscriptenPackage = emccRes.path;

    backends.native = summarizeBackend(
      "native",
      { binary: nativeRes },
      "Pass --native-bin PATH or build via slices/lean-zip/run-vir-parity.mjs",
    );
    backends["vir-fallback"] = summarizeBackend(
      "vir-fallback",
      {
        wasm: virWasmRes,
        irpkg: fallbackIrpkgRes,
        probeIrpkg: probeRes,
        runtimeJs: { path: virRuntimeJsPath, exists: virRuntimeJsExists, source: "vir-root" },
      },
      "Pass --vir-wasm/--vir-fallback-irpkg or build via slices/lean-zip/run-vir-parity.mjs --route vir-fallback",
    );
    backends["vir-client-native"] = summarizeBackend(
      "vir-client-native",
      {
        wasm: cnWasmRes,
        irpkg: cnIrpkgRes,
        runtimeJs: { path: virRuntimeJsPath, exists: virRuntimeJsExists, source: "vir-root" },
      },
      "Pass --vir-client-native-wasm/--vir-client-native-irpkg or build via slices/lean-zip/run-vir-parity.mjs --route vir-client-native",
    );
    backends["fir-native"] = summarizeBackend(
      "fir-native",
      firRes.roles,
      "Pass --fir-package DIR or --fir-root PATH (containing lean-zip-raw.wasm, lean-zip-raw.wasm.json, and browser adapter)",
    );
    backends.emscripten = summarizeBackend(
      "emscripten",
      emccRes.roles,
      "Pass --emscripten-package DIR or build via slices/lean-zip/emscripten/build.mjs",
    );
  } else if (slice === "prettyM") {
    const nativeRes = resolveCandidate(
      opts.nativeBin ?? null,
      [
        ...(projectDir
          ? [{ path: join(projectDir, ".lake/build/bin/prettyMSliceBench"), source: "project-dir" }]
          : []),
        ...(artifactsDir
          ? [
              {
                path: join(artifactsDir, "prettyM/vir-and-native/project/.lake/build/bin/prettyMSliceBench"),
                source: "artifacts-dir",
              },
              {
                path: join(artifactsDir, "prettyM/project/.lake/build/bin/prettyMSliceBench"),
                source: "artifacts-dir",
              },
              {
                path: join(artifactsDir, "project/.lake/build/bin/prettyMSliceBench"),
                source: "artifacts-dir",
              },
            ]
          : []),
      ],
      isRegularFile,
    );
    if (!nextOpts.nativeBin && nativeRes.exists) nextOpts.nativeBin = nativeRes.path;

    const virIrpkgRes = resolveCandidate(
      opts.virIrpkg ?? null,
      artifactsDir
        ? [
            { path: join(artifactsDir, "prettyM/vir-and-native/prettyM-vir.irpkg"), source: "artifacts-dir" },
            { path: join(artifactsDir, "prettyM/prettyM-vir.irpkg"), source: "artifacts-dir" },
            { path: join(artifactsDir, "prettyM-vir.irpkg"), source: "artifacts-dir" },
          ]
        : [],
      isRegularFile,
    );
    if (!nextOpts.virIrpkg && virIrpkgRes.exists) nextOpts.virIrpkg = virIrpkgRes.path;

    const firRes = resolvePackageCandidate(
      opts.firPackage ?? null,
      [
        ...(artifactsDir
          ? [
              { path: join(artifactsDir, "prettyM/fir"), source: "artifacts-dir" },
              { path: join(artifactsDir, "prettyM/fir-package"), source: "artifacts-dir" },
            ]
          : []),
        ...(firRoot
          ? [
              { path: join(firRoot, ".deps/validation/slices-4371/prettyM/package"), source: "fir-root" },
              { path: join(firRoot, ".deps/examples-build/prettyM"), source: "fir-root" },
            ]
          : []),
      ],
      inspectFirPrettyMPackage,
    );
    if (!nextOpts.firPackage && firRes.exists) nextOpts.firPackage = firRes.path;

    const emccRes = resolvePackageCandidate(
      opts.emscriptenPackage ?? null,
      artifactsDir
        ? [
            { path: join(artifactsDir, "prettyM/emscripten"), source: "artifacts-dir" },
            { path: join(artifactsDir, "prettyM/emscripten-4371"), source: "artifacts-dir" },
            { path: join(artifactsDir, "emscripten"), source: "artifacts-dir" },
          ]
        : [],
      inspectEmscriptenPrettyMPackage,
    );
    if (!nextOpts.emscriptenPackage && emccRes.exists) nextOpts.emscriptenPackage = emccRes.path;

    backends.native = summarizeBackend(
      "native",
      { binary: nativeRes },
      "Pass --native-bin PATH or build via slices/prettyM/run-vir-parity.mjs",
    );
    backends.vir = summarizeBackend(
      "vir",
      {
        wasm: virWasmRes,
        irpkg: virIrpkgRes,
        runtimeJs: { path: virRuntimeJsPath, exists: virRuntimeJsExists, source: "vir-root" },
      },
      "Pass --vir-wasm/--vir-irpkg or build via slices/prettyM/run-vir-parity.mjs",
    );
    backends["fir-native"] = summarizeBackend(
      "fir-native",
      firRes.roles,
      "Pass --fir-package DIR or --fir-root PATH (containing prettyM.wasm, prettyM.wasm.json, BUILD.json, prettyM-browser-adapter.mjs)",
    );
    backends.emscripten = summarizeBackend(
      "emscripten",
      emccRes.roles,
      "Pass --emscripten-package DIR or build via slices/prettyM/emscripten/build.mjs",
    );
  } else if (slice === "illuminate") {
    const nativeRes = resolveCandidate(
      opts.nativeBin ?? null,
      [
        ...(projectDir
          ? [{ path: join(projectDir, ".lake/build/bin/illuminateSliceBench"), source: "project-dir" }]
          : []),
        ...(artifactsDir
          ? [
              {
                path: join(artifactsDir, "illuminate/vir-and-native/project/.lake/build/bin/illuminateSliceBench"),
                source: "artifacts-dir",
              },
              {
                path: join(artifactsDir, "illuminate/project/.lake/build/bin/illuminateSliceBench"),
                source: "artifacts-dir",
              },
              {
                path: join(artifactsDir, "project/.lake/build/bin/illuminateSliceBench"),
                source: "artifacts-dir",
              },
            ]
          : []),
      ],
      isRegularFile,
    );
    if (!nextOpts.nativeBin && nativeRes.exists) nextOpts.nativeBin = nativeRes.path;

    const virIrpkgRes = resolveCandidate(
      opts.virIrpkg ?? null,
      artifactsDir
        ? [
            { path: join(artifactsDir, "illuminate/vir-and-native/illuminate-vir.irpkg"), source: "artifacts-dir" },
            { path: join(artifactsDir, "illuminate/illuminate-vir.irpkg"), source: "artifacts-dir" },
            { path: join(artifactsDir, "illuminate-vir.irpkg"), source: "artifacts-dir" },
          ]
        : [],
      isRegularFile,
    );
    if (!nextOpts.virIrpkg && virIrpkgRes.exists) nextOpts.virIrpkg = virIrpkgRes.path;

    const resolveIllumRuntimeForPkg = (pkgPath, pkgSource) =>
      resolveCandidate(
        opts.firRuntime ?? null,
        [
          ...(pkgPath
            ? [
                { path: join(pkgPath, "fir-wasm-runtime.mjs"), source: pkgSource },
                { path: resolve(pkgPath, "../../wasm-runtime/fir-wasm-runtime.mjs"), source: pkgSource },
                {
                  path: resolve(pkgPath, "../../../integration/wasm-runtime/fir-wasm-runtime.mjs"),
                  source: pkgSource,
                },
              ]
            : []),
          ...(firRoot
            ? [{ path: join(firRoot, "integration/wasm-runtime/fir-wasm-runtime.mjs"), source: "fir-root" }]
            : []),
        ],
        isRegularFile,
      );

    const firCandidates = [
      ...(artifactsDir
        ? [
            { path: join(artifactsDir, "illuminate/fir"), source: "artifacts-dir" },
            { path: join(artifactsDir, "illuminate/fir-package"), source: "artifacts-dir" },
          ]
        : []),
      ...(firRoot
        ? [
            { path: join(firRoot, ".deps/examples-build/illuminate"), source: "fir-root" },
            { path: join(firRoot, ".deps/validation/slices-4371/illuminate/package"), source: "fir-root" },
          ]
        : []),
    ];

    let firRes;
    let firRuntimeRes;
    if (opts.firPackage !== null && opts.firPackage !== undefined) {
      firRes = resolvePackageCandidate(opts.firPackage, [], inspectFirIlluminatePackage);
      firRuntimeRes = resolveIllumRuntimeForPkg(firRes.path, "explicit");
    } else {
      // Auto-discover the first candidate that satisfies BOTH the package AND a resolvable fir-wasm-runtime.mjs,
      // falling back to a package-only match only for diagnostic reporting if no complete pair exists.
      let firstPkgOnly = null;
      let matchedPair = null;
      for (const c of firCandidates) {
        const info = inspectFirIlluminatePackage(c.path);
        if (!info.valid) continue;
        const pkgEntry = {
          path: info.pkgDir,
          exists: true,
          source: c.source,
          roles: Object.fromEntries(
            Object.entries(info.roles).map(([role, entry]) => [
              role,
              { path: entry.path, exists: entry.exists, source: c.source },
            ]),
          ),
          missing: [],
        };
        const rtEntry = resolveIllumRuntimeForPkg(info.pkgDir, c.source);
        if (rtEntry.exists) {
          matchedPair = { firRes: pkgEntry, firRuntimeRes: rtEntry };
          break;
        }
        if (!firstPkgOnly) {
          firstPkgOnly = { firRes: pkgEntry, firRuntimeRes: rtEntry };
        }
      }
      if (matchedPair) {
        firRes = matchedPair.firRes;
        firRuntimeRes = matchedPair.firRuntimeRes;
      } else if (firstPkgOnly) {
        firRes = firstPkgOnly.firRes;
        firRuntimeRes = firstPkgOnly.firRuntimeRes;
      } else {
        firRes = resolvePackageCandidate(null, [], inspectFirIlluminatePackage);
        firRuntimeRes = resolveIllumRuntimeForPkg(null, "unresolved");
      }
    }
    if (!nextOpts.firPackage && firRes.exists) nextOpts.firPackage = firRes.path;
    if (!nextOpts.firRuntime && firRuntimeRes.exists) {
      nextOpts.firRuntime = firRuntimeRes.path;
      nextOpts._discoveredFirRuntime = true;
    }

    const emccRes = resolvePackageCandidate(
      opts.emscriptenPackage ?? null,
      artifactsDir
        ? [
            { path: join(artifactsDir, "illuminate/emscripten"), source: "artifacts-dir" },
            { path: join(artifactsDir, "illuminate/emscripten-4371"), source: "artifacts-dir" },
            { path: join(artifactsDir, "emscripten"), source: "artifacts-dir" },
          ]
        : [],
      inspectEmscriptenIlluminatePackage,
    );
    if (!nextOpts.emscriptenPackage && emccRes.exists) nextOpts.emscriptenPackage = emccRes.path;

    backends.native = summarizeBackend(
      "native",
      { binary: nativeRes },
      "Pass --native-bin PATH or build via slices/illuminate/run-vir-parity.mjs",
    );
    backends.vir = summarizeBackend(
      "vir",
      {
        wasm: virWasmRes,
        irpkg: virIrpkgRes,
        runtimeJs: { path: virRuntimeJsPath, exists: virRuntimeJsExists, source: "vir-root" },
      },
      "Pass --vir-wasm/--vir-irpkg or build via slices/illuminate/run-vir-parity.mjs",
    );
    backends["fir-native"] = summarizeBackend(
      "fir-native",
      { ...firRes.roles, firRuntime: firRuntimeRes },
      "Pass --fir-package DIR and --fir-runtime PATH (or --fir-root PATH)",
    );
    backends.emscripten = summarizeBackend(
      "emscripten",
      emccRes.roles,
      "Pass --emscripten-package DIR (containing illuminate.manifest.json, adapter, wasm, and module js)",
    );
  }

  return {
    opts: nextOpts,
    report: {
      schemaVersion: "lean-vir.hillclimb-check-env/v1",
      slice,
      virRoot,
      artifactsDir,
      firRoot,
      leanProfileSkill,
      backends,
    },
  };
}

function summarizeBackend(id, fields, hint) {
  const resolved = {};
  const missing = [];
  for (const [role, entry] of Object.entries(fields)) {
    resolved[role] = {
      path: entry.path,
      exists: entry.exists,
      source: entry.source,
    };
    if (!entry.exists) missing.push(role);
  }
  return {
    backend: id,
    ready: missing.length === 0,
    resolved,
    missing,
    ...(missing.length > 0 ? { hint } : {}),
  };
}
