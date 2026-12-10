/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
import {
  assert,
  createRuntimeModuleProject,
  join,
  readFile,
  spawnSync,
} from "./shared.mjs";

const cases = [];
const naturals = [0n, 1n, 37n, 10n ** 400n, 2n ** 2000n, 10n ** 5000n];
const maxFinite = (2n ** 1024n) - (2n ** 971n);
const overflowMidpoint = maxFinite + (2n ** 970n);
naturals.push(maxFinite, overflowMidpoint - 1n, overflowMidpoint, overflowMidpoint + 1n);
for (const power of [24n, 31n, 32n, 53n, 54n, 63n, 64n, 512n, 1024n]) {
  const pivot = 2n ** power;
  naturals.push(pivot - 1n, pivot, pivot + 1n, pivot + 2n, pivot + 3n);
}
for (const n of naturals) {
  cases.push({ entry: "ofNatBits", args: [n] });
  cases.push({ entry: "toFloatBits", args: [n] });
}
cases.push({ entry: "decimalLiteralBits", args: [] });

function scientific(m, negativeExponent, e) {
  cases.push({ entry: "scientificBits", args: [m, negativeExponent, e] });
}

const exponents = [
  0n, 1n, 21n, 22n, 23n, 308n, 309n, 323n, 324n, 325n,
  1075n, 1076n, 1_000_000n, 2n ** 32n, (2n ** 64n) + 1n, 10n ** 400n,
];
for (const e of exponents) {
  for (const m of [0n, 1n, 7n, (2n ** 53n) + 1n, 10n ** 400n, 2n ** 2000n]) {
    scientific(m, false, e);
    scientific(m, true, e);
  }
}
for (const e of [1000n, 1075n, 1076n, 2500n, 5000n]) {
  const m = 10n ** e;
  for (const delta of [-1n, 0n, 1n]) scientific(m + delta, true, e);
}

// Exercise exact midpoints and nonzero discarded tails on both sides.
// The last dyadic midpoint here is the largest-subnormal/first-normal tie.
for (const numerator of [1n, 3n, (2n ** 53n) - 1n]) {
  for (const e of [1075n, 1300n]) {
    const m = numerator * (5n ** 1075n) * (10n ** (e - 1075n));
    for (const delta of [-1n, 0n, 1n]) scientific(m + delta, true, e);
  }
}
const stickyScale = 1200n;
const unitMidpoint = ((2n ** 53n) + 1n) * (5n ** 53n) * (10n ** (stickyScale - 53n));
for (const midpoint of [unitMidpoint, overflowMidpoint * (10n ** stickyScale)]) {
  for (const delta of [-1n, 0n, 1n]) scientific(midpoint + delta, true, stickyScale);
}

function checkClosure(descriptor, label) {
  const modelModules = descriptor.packages
    .map(member => member.module)
    .filter(name => name.startsWith("Init.Data.Float.Model."));
  assert.deepEqual(modelModules, [], label);
}

const directory = await mkdtemp(join(tmpdir(), "vir-float-conversions-"));
try {
  const source = await readFile(new URL("../../fixtures/runtime/FloatConversions.lean", import.meta.url), "utf8");
  const project = await createRuntimeModuleProject(join(directory, "modules"), { FloatConversions: source });
  const built = project.build(["FloatConversions"]);
  assert.equal(built.status, 0, built.stderr + built.stdout);

  const input = join(directory, "cases.txt");
  await writeFile(input, cases.map(({ entry, args }) => [entry, ...args].join(" ")).join("\n"));
  const native = spawnSync("lake", ["env", "lean", "--run", "FloatConversions.lean", input], {
    cwd: project.directory,
    encoding: "utf8",
    timeout: 120_000,
  });
  assert.ifError(native.error);
  assert.equal(native.status, 0, native.stdout + native.stderr);
  const expected = native.stdout.trim().split("\n").map(BigInt);
  assert.equal(expected.length, cases.length);

  const descriptor = join(directory, "float-conversions.irpkg-set.json");
  const report = join(directory, "float-conversions.report.md");
  const generated = project.runVirIrpkg([
    join(directory, "float-conversions.irpkg"), report,
    "--module-set-output", descriptor, join(directory, "parts"),
    "FloatConversions", "float-conversions.irpkg", "parts",
    "--target-marked-module", "FloatConversions",
  ]);
  assert.equal(generated.status, 0, generated.stderr + generated.stdout);
  const packageSet = JSON.parse(await readFile(descriptor, "utf8"));
  checkClosure(packageSet, "Float conversion imports must exclude the Float model");
  const declarations = await readFile(report, "utf8");
  assert.ok(declarations.includes('Float.ofNat` -> `lean_float_of_nat`'));
  assert.ok(declarations.includes('Float.ofScientific` -> `vir_float_of_scientific`'));
  const irPackageSet = await Promise.all(packageSet.packages.map(member => readFile(join(directory, member.path))));

  for (const profile of ["vir-upstream.wasm", "vir-upstream.dev.wasm"]) {
    const wasmBytes = await readFile(new URL(`../../web/public/${profile}`, import.meta.url));
    const runtime = await createVirRuntime({ wasmBytes, irPackageSet });
    try {
      for (const [i, { entry, args }] of cases.entries()) {
        const actual = runtime.call(`FloatConversions.${entry}`, ...(args.length === 0 ? [undefined] : args));
        assert.equal(actual, expected[i], `${profile}, case ${i} (${entry})`);
      }
    } finally { runtime.dispose(); }
  }

  const slides = spawnSync("lake", ["build", "+SlidesCanvas:vir"], {
    cwd: new URL("../../", import.meta.url),
    encoding: "utf8",
    timeout: 120_000,
  });
  assert.ifError(slides.error);
  assert.equal(slides.status, 0, slides.stderr + slides.stdout);
  const slidesSet = await readFile(
    new URL("../../.lake/build/vir/module-sets/SlidesCanvas.irpkg-set.json", import.meta.url), "utf8",
  );
  checkClosure(JSON.parse(slidesSet), "SlidesCanvas must exclude the Float model");
} finally { await rm(directory, { recursive: true, force: true }); }
console.log(`Float conversion smoke ok: ${cases.length} bit-parity cases per Wasm profile and two model-free package sets`);
