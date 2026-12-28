/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */

import assert from "node:assert/strict";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import * as React from "react";
import { renderToString } from "react-dom/server";
import { build } from "esbuild";
import { wasmDevPublicFile, wasmPublicFile } from "../../scripts/packages/browser-package-config.mjs";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createVirRuntime } from "../../web/src/vir-runtime-node.js";
import { evaluate, launchChromium, openChromiumPage } from "../browser/harness.mjs";
import { generateIrPackage } from "./shared.mjs";

const directory = await mkdtemp(join(tmpdir(), "vir-react-lean-ref-"));
let chromium;
let cdp;
try {
  const sourcePath = join(directory, "ReactLeanRef.lean");
  await writeFile(sourcePath, `module
public meta import Vir.Attributes
public import Vir.UI.React
public section
open Lean.Vir Lean.Vir.React
namespace ReactLeanRef

@[vir_export] def useTracker (initial : Nat) :
    ReactM ((Unit → RuntimeM Nat) × (Unit → RuntimeM Nat)) := do
  let clicks ← UI.React.useLeanRef initial
  let effects ← UI.React.useLeanRef (0 : Nat)
  UI.React.useBrowserLayoutEffect (deps := ← deps#[]) do
    effects.modify (· + 1)
    return none
  let bump : Unit → RuntimeM Nat := fun _ => do
    clicks.modify (· + 1)
    clicks.get
  let readEffects : Unit → RuntimeM Nat := fun _ => effects.get
  return (bump, readEffects)

end ReactLeanRef
`);
  const pkg = join(directory, "lean-ref.irpkg");
  await generateIrPackage("ReactLeanRef", sourcePath, pkg, "marked");

  const bundle = (mode, globalName) => build({
    entryPoints: [fileURLToPath(new URL("../browser/react-lean-ref-entry.js", import.meta.url))],
    bundle: true, write: false, format: "iife", globalName,
    platform: "browser", target: "chrome120",
    define: { "process.env.NODE_ENV": JSON.stringify(mode) },
  });
  const [packageBytes, development, production] = await Promise.all([
    readFile(pkg), bundle("development", "virLeanRefDev"), bundle("production", "virLeanRefProd"),
  ]);

  // Verify SSR renderToString succeeds without reading or mutating refs during render.
  const ssrRuntime = await createVirRuntime({
    wasmBytes: await readFile(new URL(`../../web/public/${wasmPublicFile}`, import.meta.url)),
    irPackageSet: [packageBytes],
    hostBindings: createBrowserReactHostBindings(),
  });
  try {
    let ssrHandle = null;
    function SsrView() {
      ssrHandle = ssrRuntime.call("ReactLeanRef.useTracker", 7n);
      return React.createElement("span", null, "ready");
    }
    assert.equal(renderToString(React.createElement(SsrView)), "<span>ready</span>");
    assert.equal(ssrHandle.fst(), 8n);
    assert.equal(ssrHandle.snd(), 0n);
    assert.equal(ssrRuntime.failure, null);
  } finally {
    ssrRuntime.dispose();
  }
  assert.equal(ssrRuntime.exports.vir_resource_roots_active(), 0);

  chromium = await launchChromium();
  cdp = await openChromiumPage(chromium);
  for (const built of [development, production]) {
    await evaluate(cdp, built.outputFiles[0].text + "\nvoid 0;");
  }
  for (const profile of [wasmPublicFile, wasmDevPublicFile]) {
    const wasm = await readFile(new URL(`../../web/public/${profile}`, import.meta.url));
    const check = await evaluate(cdp, `(async () => {
      const bytes = encoded => Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
      try {
        const wasm = bytes("${wasm.toString("base64")}"), pkg = bytes("${packageBytes.toString("base64")}");
        await virLeanRefProd.checkUseLeanRef(wasm, pkg);
        await virLeanRefDev.checkUseLeanRef(wasm, pkg);
        return { ok: true };
      } catch (error) { return { ok: false, error: error.stack ?? String(error) }; }
    })()`);
    assert.equal(check.ok, true, `${profile}: ${check.error ?? "failed"}`);
    console.log(`UI.React.useLeanRef (dev+prod React, ${profile}) PASS`);
  }
} finally {
  cdp?.close();
  await chromium?.close();
  await rm(directory, { recursive: true, force: true });
}
