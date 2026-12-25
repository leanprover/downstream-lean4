#!/usr/bin/env node
/**
 * Build a lean-zip Emscripten Wasm package directly from unmodified upstream
 * `ejgallego/lean-zip` + `ejgallego/lean-zip-common` using FIR's
 * `integration/lcnf-c-wasm/build-emscripten.sh`.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { assertPathsNoOverlap, isEqualOrDescendant, resolveCanonicalPath } from "../../path-guard.mjs";

const emscriptenDir = dirname(fileURLToPath(import.meta.url));
const sliceDir = resolve(emscriptenDir, "..");

function requireValue(argv, index, flag) {
  if (index >= argv.length) throw new Error(`missing value for ${flag}`);
  return argv[index];
}

function parseArgs(argv) {
  const opts = {
    leanZip: null,
    zipCommon: null,
    firRoot: null,
    depsRoot: null,
    outDir: null,
    projectDir: null,
    runtimeProfile: "unthreaded",
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--lean-zip") opts.leanZip = requireValue(argv, ++i, arg);
    else if (arg === "--zip-common") opts.zipCommon = requireValue(argv, ++i, arg);
    else if (arg === "--fir-root") opts.firRoot = requireValue(argv, ++i, arg);
    else if (arg === "--deps-root") opts.depsRoot = requireValue(argv, ++i, arg);
    else if (arg === "--out") opts.outDir = requireValue(argv, ++i, arg);
    else if (arg === "--project-dir") opts.projectDir = requireValue(argv, ++i, arg);
    else if (arg === "--runtime-profile") opts.runtimeProfile = requireValue(argv, ++i, arg);
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (!["unthreaded", "threaded"].includes(opts.runtimeProfile)) {
    throw new Error(`invalid --runtime-profile "${opts.runtimeProfile}"; expected unthreaded|threaded`);
  }
  if (!opts.leanZip || !opts.zipCommon || !opts.firRoot || !opts.outDir) {
    throw new Error(
      "usage: node build.mjs --lean-zip PATH --zip-common PATH --fir-root PATH --out DIR [--deps-root PATH] [--project-dir PATH] [--runtime-profile unthreaded|threaded]",
    );
  }
  return opts;
}

function filesUnder(root, suffix) {
  const out = [];
  if (!existsSync(root)) return out;
  const walk = (dir) => {
    for (const entry of readdirSync(dir, { withFileTypes: true })) {
      const p = join(dir, entry.name);
      if (entry.isDirectory()) walk(p);
      else if (entry.isFile() && p.endsWith(suffix)) out.push(p);
    }
  };
  walk(root);
  return out.sort();
}

function run(cmd, args, opts = {}) {
  return execFileSync(cmd, args, {
    encoding: "utf8",
    stdio: "inherit",
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
}

function verifyCleanCheckout(root, expectedRev, label) {
  const top = realpathSync(
    execFileSync("git", ["-C", root, "rev-parse", "--show-toplevel"], { encoding: "utf8" }).trim(),
  );
  assert.equal(top, root, `${label} must be a Git worktree root`);
  const head = execFileSync("git", ["-C", root, "rev-parse", "HEAD"], { encoding: "utf8" }).trim();
  assert.equal(head, expectedRev, `${label} revision mismatch`);
  const dirty = execFileSync("git", ["-C", root, "status", "--porcelain"], { encoding: "utf8" }).trim();
  assert.equal(dirty, "", `${label} checkout must be clean`);
}

/**
 * Validate all build output/project/staging paths against pinned upstream
 * checkouts and FIR inputs in BOTH directions before creating or deleting any
 * directory.
 */
export async function assertBuildPathsSafe({
  outDir,
  projectDir,
  stagingRoot = null,
  leanZipRoot,
  zipCommonRoot,
  firRoot = null,
  depsRoot = null,
}) {
  const managed = [
    { label: "--out", path: outDir },
    { label: "--project-dir", path: projectDir },
  ];
  if (stagingRoot) managed.push({ label: "stagingRoot", path: stagingRoot });

  const pinnedSources = [
    { label: "lean-zip", path: leanZipRoot },
    { label: "zip-common", path: zipCommonRoot },
  ];
  await assertPathsNoOverlap(managed, pinnedSources);

  // Also ensure --out / --project-dir / stagingRoot never contain FIR or deps roots
  // (nor may stagingRoot overlap --project-dir).
  const canonicalOut = await resolveCanonicalPath(outDir);
  const canonicalProject = await resolveCanonicalPath(projectDir);
  const externalInputs = [
    ...(firRoot ? [{ label: "--fir-root", path: await resolveCanonicalPath(firRoot) }] : []),
    ...(depsRoot ? [{ label: "--deps-root", path: await resolveCanonicalPath(depsRoot) }] : []),
  ];
  for (const ext of externalInputs) {
    if (isEqualOrDescendant(ext.path, canonicalOut)) {
      throw new Error(`--out (${canonicalOut}) must not contain ${ext.label} (${ext.path})`);
    }
    if (isEqualOrDescendant(ext.path, canonicalProject)) {
      throw new Error(
        `--project-dir (${canonicalProject}) must not contain ${ext.label} (${ext.path})`,
      );
    }
  }
  if (stagingRoot) {
    await assertPathsNoOverlap(
      [{ label: "stagingRoot", path: stagingRoot }],
      [
        { label: "--project-dir", path: projectDir },
        ...(firRoot ? [{ label: "--fir-root", path: firRoot }] : []),
        ...(depsRoot ? [{ label: "--deps-root", path: depsRoot }] : []),
      ],
    );
  }
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const slice = JSON.parse(readFileSync(join(sliceDir, "slice.json"), "utf8"));
  const leanZipRoot = realpathSync(opts.leanZip);
  const zipCommonRoot = realpathSync(opts.zipCommon);
  const firRoot = realpathSync(opts.firRoot);
  const outDir = resolve(opts.outDir);
  const projectDir = resolve(opts.projectDir ?? join(outDir, "project"));
  const depsRoot = resolve(opts.depsRoot ?? join(firRoot, ".deps/lcnf-c-wasm"));

  const firToolchain = readFileSync(join(firRoot, "lean-toolchain"), "utf8").trim();
  const builder = join(firRoot, "integration/lcnf-c-wasm/build-emscripten.sh");
  assert.ok(existsSync(builder), `FIR build-emscripten.sh not found: ${builder}`);

  verifyCleanCheckout(leanZipRoot, slice.sources["lean-zip"].revision, "lean-zip");
  verifyCleanCheckout(zipCommonRoot, slice.sources["zip-common"].revision, "zip-common");

  await assertBuildPathsSafe({
    outDir,
    projectDir,
    leanZipRoot,
    zipCommonRoot,
    firRoot,
    depsRoot,
  });

  mkdirSync(projectDir, { recursive: true });
  writeFileSync(join(projectDir, "lean-toolchain"), `${firToolchain}\n`);
  writeFileSync(
    join(projectDir, "lakefile.lean"),
    `import Lake
open System Lake DSL

package «emscripten_slice_lean_zip»

lean_lib «ZipForStd» where
  srcDir := ${JSON.stringify(zipCommonRoot)}

lean_lib «ZipCommon» where
  srcDir := ${JSON.stringify(zipCommonRoot)}

lean_lib «Zip» where
  srcDir := ${JSON.stringify(leanZipRoot)}

lean_lib «VirSliceLeanZip» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}
`,
  );

  // Build C files for EmscriptenExports + transitive lean-zip modules
  run("lake", ["build", "+VirSliceLeanZip.EmscriptenExports:c"], { cwd: projectDir });

  // Always use a freshly created private staging directory under outDir and
  // remove only that owned directory in finally so pre-existing trees are never deleted.
  mkdirSync(outDir, { recursive: true });
  const stagingRoot = mkdtempSync(join(outDir, ".staging-"));
  try {
    cpSync(
      join(sliceDir, "lean/VirSliceLeanZip/EmscriptenExports.lean"),
      join(stagingRoot, "EmscriptenExports.lean"),
    );
    for (const lib of ["Zip", "ZipCommon", "ZipForStd"]) {
      const src = join(projectDir, ".lake/build/lib/lean", lib);
      if (existsSync(src)) cpSync(src, join(stagingRoot, lib), { recursive: true });
    }

    const generatedC = ["Zip", "ZipCommon", "ZipForStd"].flatMap((lib) =>
      filesUnder(join(projectDir, ".lake/build/ir", lib), ".c"),
    );
    assert.ok(generatedC.length >= 20, `expected lean-zip generated C files, found ${generatedC.length}`);

    const cInputs = [
      join(emscriptenDir, "lean-zip-bridge.c"),
      join(leanZipRoot, "c/bytearray_wide_ffi.c"),
      ...generatedC,
      join(emscriptenDir, "lean-runtime-abi.c"),
    ];
    const stagedCDir = join(stagingRoot, "c");
    mkdirSync(stagedCDir, { recursive: true });
    const stagedCSources = cInputs.map((src, idx) => {
      const dst = join(stagedCDir, `${String(idx).padStart(3, "0")}-${basename(src)}`);
      let text = readFileSync(src, "utf8");
      const hdr = "#include <lean/lean.h>";
      assert.ok(text.includes(hdr), `C source missing ${hdr}: ${src}`);
      text = text.replace(hdr, `#ifndef LEAN_EMSCRIPTEN\n#define LEAN_EMSCRIPTEN 1\n#endif\n${hdr}`);
      if (generatedC.includes(src)) {
        text = text.replaceAll("lean_byte_array_copy_slice(", "fir_lean_byte_array_copy_slice_u8(");
        text = text.replaceAll("l_ByteArray_extract(", "fir_lean_byte_array_extract_u8(");
      }
      writeFileSync(dst, text);
      return dst;
    });

    const buildArgs = [
      "--runtime-profile",
      opts.runtimeProfile,
      "--root",
      stagingRoot,
      "--out-dir",
      outDir,
      "--name",
      "lean-zip-emscripten",
      "--heap-view",
      "--export",
      "fir_lean_zip_c_input_alloc",
      "--export",
      "fir_lean_zip_c_compress",
      "--export",
      "fir_lean_zip_c_result_ptr",
      "--export",
      "fir_lean_zip_c_result_len",
      "--export",
      "fir_lean_zip_c_release",
    ];
    for (const cFile of stagedCSources) {
      buildArgs.push("--extra-c-source", cFile);
    }
    buildArgs.push(join(stagingRoot, "EmscriptenExports.lean"));

    run("bash", [builder, ...buildArgs], {
      cwd: firRoot,
      env: {
        ...process.env,
        FIR_LCNF_C_WASM_DEPS: depsRoot,
        LEAN_PATH: stagingRoot,
      },
    });
  } finally {
    rmSync(stagingRoot, { recursive: true, force: true });
  }
  verifyCleanCheckout(leanZipRoot, slice.sources["lean-zip"].revision, "lean-zip (post-build)");
  verifyCleanCheckout(zipCommonRoot, slice.sources["zip-common"].revision, "zip-common (post-build)");
  console.log(`Built lean-zip Emscripten package in ${outDir}`);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((error) => {
    console.error(error instanceof Error ? error.stack : error);
    process.exitCode = 1;
  });
}
