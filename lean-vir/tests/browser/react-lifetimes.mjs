/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

import * as esbuild from "esbuild";

import { evaluate, launchChromium, openChromiumPage } from "./harness.mjs";
import {
  hostPackageFile,
  packageSpecs,
  wasmPublicFile,
} from "../../scripts/packages/browser-package-config.mjs";

const resultKey = "__leanVirReactRefLifetimeSmoke";
const strictModeResultKey = "__leanVirReactStrictModeSmoke";
const hoverLifecycleResultKey = "__leanVirInfoviewHoverLifecycleSmoke";
const browserProbeBundles = new Map();

export async function smokeBrowserReactLifetimes(cdp, artifactDirectory) {
  await smokeBrowserReactRefLifetime(cdp);
  await smokeBrowserReactStrictModeLifetime(cdp);
  await smokeBrowserInfoviewHoverLifecycle(cdp);
  await smokeBrowserReactUseId(cdp, artifactDirectory);
  await smokeBrowserNativeInfoviewUpdates(cdp, artifactDirectory);
  await smokeBrowserJsObjects(cdp, artifactDirectory);
}

async function smokeBrowserInfoviewHoverLifecycle(cdp) {
  const source = await bundledBrowserProbe(
    "./hover-lifecycle-entry.js",
    "production",
  );
  await evaluateBrowserProbe(
    cdp,
    source,
    "lean-vir-infoview-hover-lifecycle-smoke.js",
  );
  const result = await evaluate(
    cdp,
    `globalThis[${JSON.stringify(hoverLifecycleResultKey)}]`,
  );
  if (result?.ok !== true) {
    throw new Error(
      `Infoview hover lifecycle browser probe failed: ${result?.error?.message ?? JSON.stringify(result)}`,
    );
  }
  assert.deepEqual(result.value, {
    activeBeforeDispose: 1,
    activeAfterDispose: 0,
    constructed: 1,
    disconnected: 1,
    updatesBeforeDispose: 2,
    updatesAfterDispose: 2,
    reentrantError: "host lifecycle cannot register active resources while disposing or disposed",
  });
}

export async function smokeBrowserNativeInfoviewUpdates(
  cdp,
  artifactDirectory = fileURLToPath(new URL("../../web/public/", import.meta.url)),
) {
  const nativeInfoviewFile = packageSpecs.find(spec => spec.id === "native-infoview").file;
  const [wasm, pkg, nativePkg, source] = await Promise.all([
    ...[wasmPublicFile, hostPackageFile].map((file) =>
      readFile(resolve(artifactDirectory, file))),
    readFile(resolve(artifactDirectory, nativeInfoviewFile)),
    bundledBrowserProbe("./react-native-infoview-entry.js", "development"),
  ]);
  await evaluateBrowserProbe(cdp, source, "lean-vir-native-infoview-updates-smoke.js");
  const result = await evaluate(cdp,
    `runVirNativeInfoviewUpdates(${JSON.stringify([...wasm])},${JSON.stringify([...nativePkg])}).then(
      value => ({ ok: true, value }),
      error => ({ ok: false, error: error.stack ?? String(error),
        causes: error.errors?.map(cause => cause.stack ?? String(cause)) })
    )`);
  assert.equal(result.ok, true, JSON.stringify(result));
  assert.ok(result.value.checks >= 50, "native goals and interactive-code acceptance ran");
  assert.deepEqual(result.value.warnings, [], "native infoview React warnings");
  const authoring = await evaluate(cdp,
    `runProofWidgetsNativeChildren(${JSON.stringify([...wasm])},${JSON.stringify([...pkg])})`);
  assert.equal(authoring, true);
  return result.value;
}

/** Object literals from Lean: exact fields, one object per run, and React's view of them. */
export async function smokeBrowserJsObjects(
  cdp,
  artifactDirectory = fileURLToPath(new URL("../../web/public/", import.meta.url)),
) {
  const [wasm, pkg, source] = await Promise.all([
    ...[wasmPublicFile, hostPackageFile].map((file) =>
      readFile(resolve(artifactDirectory, file))),
    bundledBrowserProbe("./js-objects-entry.js", "development"),
  ]);
  await evaluateBrowserProbe(cdp, source, "lean-vir-js-objects-smoke.js");
  const result = await evaluate(cdp,
    `runJsObjects(${JSON.stringify([...wasm])},${JSON.stringify([...pkg])})`);
  assert.deepEqual(result.errors, []);
  assert.deepEqual(result.debug, { quiet: ["label", "onPress", "data-kind"], quietConversions: 0,
    on: ["label", "onPress", "data-id", "style"], conversions: 1, opacity: 1, objects: 3 });
  const rewritten = { on: false, size: 3, raw: 7, dark: false };
  assert.deepEqual(result.rewritten, [{ ...rewritten, label: "x" }, { ...rewritten, limit: 8, mode: "no-cors" }]);
  assert.deepEqual(result.requests, result.sameRequests);
  assert.deepEqual(result.passOn, { missing: true, given: true });
  assert.equal(result.passOnHtml[0], "<div>nonenone</div>");
  assert.match(result.passOnHtml[1], /^<div style="display: grid;.*">childnone<\/div>$/u);
  assert.deepEqual(result.options, [
    { mode: "side", once: true },
    { mode: "side", delay: 2, once: true },
    { mode: "full", delay: 2, once: true },
    { mode: "side" },
    { mode: "side", delay: 2 },
  ]);
  assert.equal(result.plain, true);
  // The copy happens before the call that changes `count`.
  assert.deepEqual(result.order.js, { mode: "full", delay: 5, count: 6 });
  assert.deepEqual(result.order.lean, result.order.js);
  // Lean shares equal constants between functions, so the first count is not fixed.
  assert.ok(result.constants.conversions.shift() > 0);
  assert.deepEqual(result.constants, { conversions: [0, 0], others: [0, 0, 0],
    value: { mode: "constant text", delay: 2 }, fresh: true });
  const open = { flag: true, count: 1, low: -2.5, inner: { flag: false }, last: 3 };
  assert.deepEqual(result.open, [open, { ...open, delay: 2 }]);
  assert.deepEqual(result.style, { display: "grid", gap: "8px", opacity: 0.5, "--accent": "red" });
  const names = Array.from({ length: 34 }, (_, index) => `p${index}`);
  assert.deepEqual(result.many, [0, 33, 99].map(skip =>
    ["first", ...names.filter((_, index) => index !== skip), "last"]));
  assert.equal(result.borderAbsent, true);
  assert.equal(result.border, "1px solid");
  assert.equal(result.sameProps, true);
  assert.equal(result.sameFields, true);
  assert.deepEqual(result.copy, { fresh: true, label: "Pet", original: "Feed", keepsStyle: true,
    keys: ["label", "style", "onPress"] });
  assert.equal(result.getter.reads, 1);
  assert.equal(result.gotStyle, true);
  // Same style, callback and label: only the first of three parent renders reaches the child.
  assert.equal(result.heldRenders, 1);
  // A new style each time defeats memo, as in TypeScript.
  assert.equal(result.inlineRenders, 2);
}

export async function smokeBrowserReactUseId(
  cdp,
  artifactDirectory = fileURLToPath(new URL("../../web/public/", import.meta.url)),
) {
  const [wasm, pkg, source] = await Promise.all([
    ...[wasmPublicFile, hostPackageFile].map((file) =>
      readFile(resolve(artifactDirectory, file))),
    bundledBrowserProbe("./react-use-id-entry.js", "development"),
  ]);
  await evaluateBrowserProbe(cdp, source, "lean-vir-react-use-id-smoke.js");
  const result = await evaluate(cdp,
    `runVirReactUseId(${JSON.stringify([...wasm])},${JSON.stringify([...pkg])}).then(
      value => ({ ok: true, value }),
      error => ({ ok: false, error: error.stack ?? String(error),
        causes: error.errors?.map(cause => cause.stack ?? String(cause)) })
    )`);
  assert.equal(result.ok, true, JSON.stringify(result));
  assert.deepEqual(result.value, [
    { strict: false, instances: 3, distinctIds: 6 },
    { strict: true, instances: 3, distinctIds: 6 },
  ]);
  return result.value;
}

async function smokeBrowserReactRefLifetime(cdp) {
  const source = await bundledBrowserProbe(
    "./react-ref-lifetime-entry.js",
    "production",
  );
  await evaluateBrowserProbe(
    cdp,
    source,
    "lean-vir-react-ref-lifetime-smoke.js",
  );
  const result = await evaluate(
    cdp,
    `globalThis[${JSON.stringify(resultKey)}]`,
  );
  if (result?.ok !== true) {
    throw new Error(
      `React ref lifetime browser probe failed: ${result?.error?.message ?? JSON.stringify(result)}`,
    );
  }
  assert.deepEqual(result.value, {
    unattached: "payload",
    attached: "react-ref-target",
    cleared: null,
  });
}

async function smokeBrowserReactStrictModeLifetime(cdp) {
  const source = await bundledBrowserProbe(
    "./react-strict-mode-entry.js",
    "development",
  );
  await evaluateBrowserProbe(
    cdp,
    source,
    "lean-vir-react-strict-mode-smoke.js",
  );
  const result = await evaluate(
    cdp,
    `globalThis[${JSON.stringify(strictModeResultKey)}]`,
  );
  if (result?.ok !== true) {
    throw new Error(
      `React Strict Mode lifetime browser probe failed: ${result?.error?.message ?? JSON.stringify(result)}`,
    );
  }
  assert.equal(
    result.value.strict.renders,
    2,
    "Strict Mode must perform its development render replay",
  );
  assert.deepEqual(result.value.strict, { renders: 2, setups: 2, cleanups: 2 });
  assert.ok(
    result.value.lanes.renders.includes("urgent"),
    "the urgent React lane must render",
  );
  assert.equal(
    result.value.lanes.renders.at(-1),
    "transition",
    "the queued transition lane must commit last",
  );
  assert.equal(result.value.lanes.initialExact, true);
  assert.equal(result.value.lanes.finalExact, true);
  assert.equal(result.value.reducer.exact, true);
  assert.ok(
    result.value.reducer.calls >= 1,
    "React must invoke the exact reducer callback",
  );
  assert.equal(result.value.memo.exactDependencies, true);
  assert.equal(result.value.memo.exactResult, true);
  assert.equal(result.value.component.mounts, 2);
  assert.equal(result.value.component.cleanups, 1);
  assert.equal(result.value.component.text, "replacement:0");
  assert.equal(result.value.nestedComponent.mounts, 2);
  assert.equal(result.value.nestedComponent.cleanups, 1);
  assert.equal(result.value.nestedComponent.text, "replacement:0");
  assert.ok(
    result.value.abandoned.renders >= 1,
    "Suspense must start at least one discarded render",
  );
}

async function evaluateBrowserProbe(cdp, source, sourceName) {
  await evaluate(cdp, `${source}\nvoid 0;\n//# sourceURL=${sourceName}`);
}

async function bundledBrowserProbe(entry, nodeEnv) {
  const cacheKey = `${nodeEnv}:${entry}`;
  const cached = browserProbeBundles.get(cacheKey);
  if (cached !== undefined) return cached;
  const result = await esbuild.build({
    entryPoints: [fileURLToPath(new URL(entry, import.meta.url))],
    bundle: true,
    define: {
      "process.env.NODE_ENV": JSON.stringify(nodeEnv),
    },
    format: "iife",
    legalComments: "none",
    minify: true,
    platform: "browser",
    target: ["chrome120"],
    write: false,
  });
  const output = result.outputFiles?.[0];
  if (output === undefined) {
    throw new Error(
      `React lifetime browser probe did not produce a bundle for ${entry}`,
    );
  }
  browserProbeBundles.set(cacheKey, output.text);
  return output.text;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const chromium = await launchChromium();
  let cdp;
  try {
    cdp = await openChromiumPage(chromium);
    await smokeBrowserReactLifetimes(cdp);
    console.log("React browser checks passed: refs, Strict Mode, lifetimes, real-Lean/Wasm useId, native infoview updates and object literals");
  } finally {
    cdp?.close();
    await chromium.close();
  }
}
