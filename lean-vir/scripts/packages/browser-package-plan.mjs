/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { resolve } from "node:path";
import { repositoryRoot } from "../repository-paths.mjs";
import { mapWithLimit } from "../process-utils.mjs";
import { fixtureRoots } from "../../fixtures/fixture-manifest.mjs";

/** Select each package once, even when both its id and filename are requested. */
export function selectBrowserPackages(specs, selectors) {
  for (const selector of selectors) {
    if (!specs.some((spec) => spec.id === selector || spec.file === selector)) {
      throw new Error(
        `unknown package ${JSON.stringify(selector)}; available packages: ` +
          specs.map((spec) => `${spec.id} (${spec.file})`).join(", "),
      );
    }
  }
  return selectors.size === 0
    ? [...specs]
    : specs.filter(
        (spec) => selectors.has(spec.id) || selectors.has(spec.file),
      );
}

/** Validate every destination before generators can write concurrently. */
export function planBrowserPackageOutputs(specs) {
  const owners = new Map();
  return specs.map((spec) => {
    const packagePath = `build/generated/${spec.file}`;
    const reportPath = spec.report ?? packagePath.replace(/\.irpkg$/, ".report.md");
    const publicPath = `web/public/${spec.file}`;
    for (const path of [packagePath, reportPath, publicPath]) {
      const key = resolve(repositoryRoot, path);
      if (owners.has(key)) {
        throw new Error(
          `browser package output collision at ${JSON.stringify(path)}: ${owners.get(key)} conflicts with ${spec.id}`,
        );
      }
      owners.set(key, spec.id);
    }
    return { spec, packagePath, reportPath, publicPath };
  });
}

/** Validate the entire catalog before returning the requested output plans. */
export function planSelectedBrowserPackageOutputs(specs, selectors) {
  const selected = selectBrowserPackages(specs, selectors);
  const outputs = planBrowserPackageOutputs(specs);
  const outputBySpec = new Map(outputs.map((output) => [output.spec, output]));
  return selected.map((spec) => outputBySpec.get(spec));
}

/** Pure root-union plan. Source paths select catalog entries, never compiler inputs. */
export function planBrowserPackage(spec, fixtures) {
  const exported = new Map();
  const internal = new Map();
  function add(targets, module, roots) {
    const selected = targets.get(module) ?? new Set();
    for (const root of roots) selected.add(root);
    targets.set(module, selected);
  }
  for (const target of spec.targets ?? []) {
    add(target.packageOnly ? internal : exported, target.module, target.roots);
  }
  const moduleBySource = new Map(
    (spec.fixtureInputs ?? []).map(({ source, module }) => [source, module]),
  );
  for (const fixture of fixtures) {
    const module = moduleBySource.get(fixture.source);
    if (module !== undefined) add(exported, module, fixtureRoots(fixture));
  }
  const modules = [...new Set([...exported.keys(), ...internal.keys()])];
  if (modules.length === 0)
    throw new Error(`${spec.id}: package has no module targets`);
  const targetArgs = [
    ...[...exported].flatMap(([module, roots]) => [
      "--target-module",
      module,
      ...roots,
    ]),
    ...[...internal].flatMap(([module, roots]) => [
      "--package-module",
      module,
      ...roots,
    ]),
  ];
  return { modules, targetArgs };
}

// A single demo generator can use about 1 GiB. Allow room for the rest
// of the build and cap automatic parallelism even on large machines.
export function browserPackageJobs(configured, parallelism, availableBytes) {
  if (!configured) {
    const memoryLimit = Math.max(1, Math.floor(availableBytes / (2 * 1024 ** 3)));
    return Math.min(3, parallelism, memoryLimit);
  }
  if (!/^[1-9]\d*$/.test(configured) || !Number.isSafeInteger(Number(configured)))
    throw new Error("VIR_PACKAGE_JOBS must be a positive integer");
  return Number(configured);
}

/** Stop scheduling on failure and drain the in-flight generators. Results
 * stay in catalog order even when a later package finishes first. */
export async function runBrowserPackagePlans(plans, jobs, generate) {
  let failed = false;
  return mapWithLimit(plans, jobs, async (plan) => {
    if (failed) return;
    const result = await generate(plan);
    if (!result.ok) failed = true;
    return result;
  });
}
