/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import {
  browserPackageJobs,
  planBrowserPackage,
  planSelectedBrowserPackageOutputs,
  runBrowserPackagePlans,
  selectBrowserPackages,
} from "../../scripts/packages/browser-package-plan.mjs";

test("browser planning unions explicit and fixture roots by module without mutating inputs", () => {
  const spec = {
    id: "bundle",
    targets: [
      { module: "Demo.A", roots: ["a", "same"] },
      { module: "Demo.B", roots: ["b"] },
      { module: "Demo.A", roots: ["same", "extra"] },
      { module: "Demo.A", roots: ["support", "same"], packageOnly: true },
      { module: "Demo.C", roots: ["internal"], packageOnly: true },
    ],
    fixtureInputs: [{ source: "arbitrary/display.lean", module: "Demo.A" }],
  };
  const fixtures = [
    { source: "arbitrary/display.lean", entry: "a", roots: ["fixtureRoot"] },
    { source: "arbitrary/display.lean", entry: "same" },
    { source: "unselected.lean", entry: "notIncluded" },
  ];
  const before = structuredClone({ spec, fixtures });
  const plan = planBrowserPackage(spec, fixtures);
  assert.deepEqual(plan, {
    modules: ["Demo.A", "Demo.B", "Demo.C"],
    targetArgs: [
      "--target-module",
      "Demo.A",
      "a",
      "same",
      "extra",
      "fixtureRoot",
      "--target-module",
      "Demo.B",
      "b",
      "--package-module",
      "Demo.A",
      "support",
      "same",
      "--package-module",
      "Demo.C",
      "internal",
    ],
  });
  assert.deepEqual({ spec, fixtures }, before);
  assert.deepEqual(planBrowserPackage(spec, fixtures), plan);
  assert.ok(!plan.targetArgs.includes("arbitrary/display.lean"));
});

test("browser planning keeps package-only roots internal and rejects empty plans", () => {
  assert.deepEqual(
    planBrowserPackage(
      {
        id: "internal",
        targets: [{ module: "Support", roots: ["x"], packageOnly: true }],
      },
      [],
    ),
    { modules: ["Support"], targetArgs: ["--package-module", "Support", "x"] },
  );
  assert.throws(
    () => planBrowserPackage({ id: "empty" }, []),
    /empty: package has no module targets/,
  );
});

test("browser package filters deduplicate aliases and retain catalog order", () => {
  const specs = [
    { id: "a", file: "a.irpkg" },
    { id: "b", file: "b.irpkg" },
  ];
  assert.deepEqual(selectBrowserPackages(specs, new Set()), specs);
  assert.deepEqual(
    selectBrowserPackages(specs, new Set(["b.irpkg", "a", "a.irpkg"])),
    specs,
  );
  assert.deepEqual(selectBrowserPackages(specs, new Set(["a", "a.irpkg"])), [
    specs[0],
  ]);
  assert.throws(
    () => selectBrowserPackages(specs, new Set(["a", "missing"])),
    /unknown package "missing"/,
  );
  assert.throws(
    () => selectBrowserPackages(specs, new Set([""])),
    /unknown package/,
  );
});

test("automatic generation accounts for available CPUs and memory", () => {
  const GiB = 1024 ** 3;
  assert.equal(browserPackageJobs(undefined, 20, 32 * GiB), 3);
  assert.equal(browserPackageJobs("", 2, 32 * GiB), 2);
  assert.equal(browserPackageJobs(undefined, 8, 4 * GiB), 2);
  assert.equal(browserPackageJobs(undefined, 8, GiB), 1);
  assert.equal(browserPackageJobs(undefined, 8, 0), 1);
  assert.equal(browserPackageJobs("1", 8, 16 * GiB), 1);
  assert.equal(browserPackageJobs("5", 8, 16 * GiB), 5);
  assert.equal(browserPackageJobs("5", 8, 0), 5);
});

test("selected package plans validate collisions with filtered-out packages", () => {
  const specs = [
    { id: "a", file: "a.irpkg" },
    { id: "b", file: "b.irpkg", report: "web/public/a.irpkg" },
  ];
  assert.throws(
    () => planSelectedBrowserPackageOutputs(specs, new Set(["b"])),
    /browser package output collision .*a conflicts with b/,
  );
});

test("browser generation bounds concurrency and reports in catalog order", async () => {
  const started = [];
  const first = Promise.withResolvers();
  const last = Promise.withResolvers();
  const results = runBrowserPackagePlans(["a", "b", "c"], 2, async (id) => {
    started.push(id);
    if (id === "a") await first.promise;
    if (id === "c") last.resolve();
    return { id, ok: true };
  });
  assert.deepEqual(started, ["a", "b"]);
  await last.promise;
  assert.deepEqual(started, ["a", "b", "c"]);
  first.resolve();
  assert.deepEqual((await results).map(result => result.id), ["a", "b", "c"]);
});

test("a failed package stops new work and waits for running generators", async () => {
  const started = [];
  const running = Promise.withResolvers();
  const results = runBrowserPackagePlans(["a", "b", "c"], 2, async (id) => {
    started.push(id);
    if (id === "a") await running.promise;
    return { id, ok: id !== "b" };
  });
  await new Promise(resolve => setImmediate(resolve));
  running.resolve();
  assert.deepEqual(await results, [{ id: "a", ok: true }, { id: "b", ok: false }, undefined]);
  assert.deepEqual(started, ["a", "b"]);
});
