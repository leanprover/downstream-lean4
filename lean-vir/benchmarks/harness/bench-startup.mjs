/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { cpus } from "node:os";
import { dirname } from "node:path";
import { performance } from "node:perf_hooks";
import { parseArgs } from "node:util";

import { runSync } from "../../scripts/process-utils.mjs";
import { repositoryRootUrl } from "../../scripts/repository-paths.mjs";
import { resolvePackageSetInput } from "../../web/src/runtime/factory-core.js";
import {
  IR_PACKAGE_SECTION,
  irPackageManifestChecksum,
  readIrPackageInfo,
} from "../../web/src/runtime/ir-package.js";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { createBenchmarkHostBindings } from "./bench-host-bindings.mjs";
import {
  formatMs,
  median,
  parseNonnegativeInt,
  parsePositiveInt,
  sha256,
} from "./bench-utils.mjs";

const workloads = new Map([
  ["fixtures-basic", { entry: "fib", arg: 12, expected: 144n }],
  ["demo-host", {
    entry: "HostInterop.titleHandshake",
    arg: "bench",
    expected: "Lean VIR host: bench",
    hostBindings: createBenchmarkHostBindings,
  }],
]);

const { values } = parseArgs({
  options: {
    help: { type: "boolean", short: "h" },
    package: { type: "string", default: "fixtures-basic" },
    warmup: { type: "string", default: "5" },
    samples: { type: "string", default: "15" },
    json: { type: "string" },
  },
});
if (values.help) {
  console.log(
    "Usage: npm run bench:startup -- [--package fixtures-basic|demo-host] " +
    "[--warmup N] [--samples N] [--json FILE]",
  );
  process.exit(0);
}
const workload = workloads.get(values.package);
if (workload === undefined) throw new Error(`unknown package ${values.package}`);
const warmup = parseNonnegativeInt(values.warmup, "--warmup");
const samples = parsePositiveInt(values.samples, "--samples");
if (values.json !== undefined) {
  if (!values.json) throw new Error("--json requires a path");
  if (existsSync(values.json)) throw new Error(`report already exists: ${values.json}`);
}

async function readArtifact(path) {
  try {
    return await readFile(new URL(path, repositoryRootUrl));
  } catch (error) {
    if (error.code !== "ENOENT") throw error;
    throw new Error(`missing ${path}; run npm run build:demo:release`, { cause: error });
  }
}

const wasmPath = "web/public/vir-upstream.wasm";
const packagePath = `web/public/${values.package}.irpkg`;
const [wasmBytes, packageBytes] = await Promise.all([
  readArtifact(wasmPath),
  readArtifact(packagePath),
]);
const packageSet = [packageBytes];
const packageInfo = readIrPackageInfo(packageBytes);
const section = packageInfo.package.sections.find(
  ({ kind }) => kind === IR_PACKAGE_SECTION.INTERFACE_MANIFEST,
);
const payload = packageBytes.subarray(section.offset, section.offset + section.byteLength);
const expectedChecksum = payload.readBigUInt64LE(0);
// The manifest JSON follows its 64-bit checksum and 32-bit byte length.
const manifestBytes = payload.subarray(12);

const compileFactory = createVirRuntimeFactory({ wasmBytes });
const compileStart = performance.now();
const wasmModule = await compileFactory.module();
const compileMs = performance.now() - compileStart;

async function measureStartup() {
  const factory = createVirRuntimeFactory({
    wasmModule,
    hostBindings: workload.hostBindings?.(),
  });
  const start = performance.now();
  const runtime = await factory.createRuntime({ irPackageSet: packageSet });
  const created = performance.now();
  let called, result, disposeMs;
  try {
    result = runtime.call(workload.entry, workload.arg);
    called = performance.now();
  } finally {
    const disposing = performance.now();
    runtime.dispose();
    disposeMs = performance.now() - disposing;
  }
  assert.equal(result, workload.expected);
  return {
    createRuntimeMs: created - start,
    firstCallMs: called - created,
    readyMs: called - start,
    disposeMs,
  };
}

async function measure(operation) {
  const timings = [];
  for (let i = 0; i < warmup + samples; i += 1) {
    const timing = await operation();
    if (i >= warmup) timings.push(timing);
  }
  return timings;
}

const checksums = await measure(() => {
  const start = performance.now();
  const checksum = irPackageManifestChecksum(manifestBytes);
  const elapsed = performance.now() - start;
  assert.equal(checksum, expectedChecksum);
  return elapsed;
});
const preflights = await measure(async () => {
  const start = performance.now();
  await resolvePackageSetInput(compileFactory, packageSet);
  return performance.now() - start;
});
const startups = await measure(measureStartup);

function phase(samplesMs) {
  return { medianMs: median(samplesMs), samplesMs };
}

function artifact(path, bytes) {
  return { path, byteLength: bytes.byteLength, sha256: sha256(bytes) };
}

const git = (args) => runSync("git", args, { cwd: repositoryRootUrl, capture: true });
const report = {
  schema: "lean-vir.startup-bench.v1",
  generatedAt: new Date().toISOString(),
  git: { commit: git(["rev-parse", "HEAD"]), dirty: git(["status", "--short"]) !== "" },
  environment: {
    node: process.version,
    v8: process.versions.v8,
    nodeFlags: process.execArgv,
    platform: process.platform,
    arch: process.arch,
    cpu: cpus()[0]?.model ?? null,
    leanToolchain: (await readFile(new URL("lean-toolchain", repositoryRootUrl), "utf8")).trim(),
  },
  wasm: artifact(wasmPath, wasmBytes),
  package: {
    ...artifact(packagePath, packageBytes),
    version: packageInfo.package.version,
    declarationCount: packageInfo.package.declarationCount,
    manifestByteLength: manifestBytes.byteLength,
  },
  call: { entry: workload.entry, arg: workload.arg, expected: String(workload.expected) },
  warmup,
  samples,
  compileMs,
  phases: {
    manifestChecksumMs: phase(checksums),
    packagePreflightMs: phase(preflights),
    ...Object.fromEntries(
      Object.keys(startups[0]).map((key) => [key, phase(startups.map((sample) => sample[key]))]),
    ),
  },
};

console.log(`${values.package} ${workload.entry} (${warmup} warmups, ${samples} measured samples)`);
console.log(`compileMs (once) ${formatMs(compileMs)}`);
for (const [name, { medianMs }] of Object.entries(report.phases)) {
  console.log(`${name} (median) ${formatMs(medianMs)}`);
}
if (values.json !== undefined) {
  await mkdir(dirname(values.json), { recursive: true });
  await writeFile(values.json, `${JSON.stringify(report, null, 2)}\n`, { flag: "wx" });
}
