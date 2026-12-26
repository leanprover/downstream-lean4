#!/usr/bin/env node
/**
 * Build a standalone `prettyM` Emscripten Wasm package using FIR's
 * `integration/lcnf-c-wasm/build-emscripten.sh` + `PrettyM.lean` +
 * `runtime/prettyM-bridge.c`, copying `emscripten-loader.mjs` and
 * `prettyM-emscripten-adapter.mjs` into `--out`.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, realpathSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { ensureFreshOutDir } from "../../lib/lean-profile-interop.mjs";
import { assertPathsNoOverlap } from "../../path-guard.mjs";

function requireValue(argv, index, flag) {
  if (index >= argv.length) throw new Error(`missing value for ${flag}`);
  return argv[index];
}

function parseArgs(argv) {
  const opts = {
    firRoot: null,
    depsRoot: null,
    outDir: null,
    runtimeProfile: "unthreaded",
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--fir-root") opts.firRoot = requireValue(argv, ++i, arg);
    else if (arg === "--deps-root") opts.depsRoot = requireValue(argv, ++i, arg);
    else if (arg === "--out") opts.outDir = requireValue(argv, ++i, arg);
    else if (arg === "--runtime-profile") opts.runtimeProfile = requireValue(argv, ++i, arg);
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (!["unthreaded", "threaded"].includes(opts.runtimeProfile)) {
    throw new Error(`invalid --runtime-profile "${opts.runtimeProfile}"; expected unthreaded|threaded`);
  }
  if (!opts.firRoot || !opts.outDir) {
    throw new Error(
      "usage: node build.mjs --fir-root PATH --out DIR [--deps-root PATH] [--runtime-profile unthreaded|threaded]",
    );
  }
  return opts;
}

/**
 * Reject any overlap in either direction between `--out` and `--fir-root` or
 * `--deps-root`, preventing builds from writing into any directory inside FIR
 * (e.g. `docs/`, `integration/lcnf-c-wasm/`) or wrapping FIR/deps inside `--out`.
 */
export async function assertPrettyMEmscriptenPathsSafe({ outDir, firRoot, depsRoot = null }) {
  const protectedPaths = [
    { label: "--fir-root", path: firRoot },
    ...(depsRoot ? [{ label: "--deps-root", path: depsRoot }] : []),
  ];
  await assertPathsNoOverlap([{ label: "--out", path: outDir }], protectedPaths);
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const firRoot = realpathSync(opts.firRoot);
  const outDir = resolve(opts.outDir);
  const depsRoot = resolve(opts.depsRoot ?? join(firRoot, ".deps/lcnf-c-wasm"));
  const laneDir = join(firRoot, "integration/lcnf-c-wasm");
  const builder = join(laneDir, "build-emscripten.sh");
  const bridge = join(laneDir, "runtime/prettyM-bridge.c");
  const prettyLean = join(laneDir, "PrettyM.lean");
  const loaderJs = join(laneDir, "emscripten-loader.mjs");
  const adapterJs = join(laneDir, "prettyM-emscripten-adapter.mjs");

  for (const p of [builder, bridge, prettyLean, loaderJs, adapterJs]) {
    assert.ok(existsSync(p), `missing required FIR prettyM Emscripten file: ${p}`);
  }

  await assertPrettyMEmscriptenPathsSafe({ outDir, firRoot, depsRoot });
  await ensureFreshOutDir(outDir);

  execFileSync(
    "bash",
    [
      builder,
      "--runtime-profile",
      opts.runtimeProfile,
      "--root",
      laneDir,
      "--out-dir",
      outDir,
      "--name",
      "prettyM",
      "--extra-c-source",
      bridge,
      "--heap-view",
      "--export",
      "fir_lcnf_c_pretty_input_alloc",
      "--export",
      "fir_lcnf_c_pretty_render",
      "--export",
      "fir_lcnf_c_pretty_result_ptr",
      "--export",
      "fir_lcnf_c_pretty_result_len",
      "--export",
      "fir_lcnf_c_pretty_release",
      prettyLean,
    ],
    {
      cwd: firRoot,
      stdio: "inherit",
      env: {
        ...process.env,
        FIR_LCNF_C_WASM_DEPS: depsRoot,
      },
    },
  );

  copyFileSync(loaderJs, join(outDir, "emscripten-loader.mjs"));
  copyFileSync(adapterJs, join(outDir, "prettyM-emscripten-adapter.mjs"));
  console.log(`Built prettyM Emscripten package in ${outDir}`);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((error) => {
    console.error(error instanceof Error ? error.stack : error);
    process.exitCode = 1;
  });
}
